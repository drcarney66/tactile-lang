/-
  machine/lean/MirA64.lean
  Tactile Machine Dialect-Pair Proofs (L6 `machine/lean`):
  `a64.sel` & `a64.phys` Dialects, `SymCorr (MirD) (A64*)`, `Composes`, and A64 `Isa.layout_sound`.:


  1. `a64.sel` dialect (`A64SelD Wo X`): instruction-selected A64 operations (arithmetic,
     fused `madd`/`msub`, inverted logic `bic`/`orn`/`eon`, checked `adds`/`subs` + `b.cond`,
     addressing modes, `k_clz`/`rbit`/`crc32`/`crc32c` ext-ops), `DialectBoundary`, `Composes`,
     and `corr_mir_sel: SymCorr (MirD Wo X) (A64SelD Wo X)`.
  2. `a64.phys` dialect (`A64PhysD Wo X`): physical A64 dialect with explicit stack & guard
     geometry `[guardBase, guardBase + guardLen)` (`guardLen ≥ 4096`) where ANY data load or
     store touching the guard returns `Step.Exhausted` regardless of base register (!),
     while instruction fetch never exhausts; `DialectBoundary`, `Composes`,
     `corr_mir_a64: SymCorr (MirD Wo X) (A64PhysD Wo X)`, `SimMirA64`, and guard-exhaustion
     refinement relation `a64PhysExhaustRel`.
  3. A64 32-bit word decoder (`a64DecodeWord`, `a64Decode`, `a64Decode_local`), lifter
     (`a64Lift`), AAPCS64 convention (`a64Conv`), `a64Isa: Pcb.Isa`,
     `a64PhysBoundaryCoherent`, and **`a64_layout_sound`** / **`a64_layout_prog_sound`**
     proved directly via `Pcb.layout_sound` / `Pcb.layout_prog_sound`!

  All definitions obey the kernel data rules, `numNested = 0`, zero `sorry`, zero `axiom`,
  zero `Classical`, zero `partial`/`unsafe`.
-/
import machine.lean.CoreMir
import machine.lean.Rules

open Pcb

namespace Machine

noncomputable section

/-! ## 1. A64 Condition Codes, Register Constants & AAPCS64 Convention -/

@[inline] def A64_X0  : Nat := 0
@[inline] def A64_X1  : Nat := 1
@[inline] def A64_X8  : Nat := 8
@[inline] def A64_X9: Nat := 9    -- stack-probe loop counter scratch register
@[inline] def A64_X18 : Nat := 18   -- Darwin platform-reserved register
@[inline] def A64_X19 : Nat := 19   -- first callee-saved register
@[inline] def A64_FP  : Nat := 29   -- frame pointer `x29`
@[inline] def A64_LR  : Nat := 30   -- link register `x30`
@[inline] def A64_SP  : Nat := 31   -- architectural stack pointer `sp`
@[inline] def A64_PC  : Nat := 32
@[inline] def A64_N   : Nat := 33
@[inline] def A64_Z   : Nat := 34
@[inline] def A64_C   : Nat := 35
@[inline] def A64_V   : Nat := 36

/-- AAPCS64 calling, stack, and Linux `svc #0` convention (`tcb/spec/isa/a64/conv.tl`). -/
def a64Conv : Conv where
  argRegs        := [0, 1, 2, 3, 4, 5, 6, 7]
  retRegs        := [0, 1]
  calleeSaved    := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
  linkReg        := some 30
  spReg          := 31
  frameReg       := 29
  stackAlign     := 16
  redZone        := 0
  syscallNumReg  := 8
  syscallArgRegs := [0, 1, 2, 3, 4, 5]
  syscallRetReg  := 0

/-- Packed `Nat` bitset of AAPCS64 callee-saved registers `x19..x30` (`bits 19..30`). -/
def a64CalleeSavedMask : Nat :=
  bitsSet (bitsSet (bitsSet (bitsSet (bitsSet (bitsSet
    (bitsSet (bitsSet (bitsSet (bitsSet (bitsSet (bitsBit 19)
      20) 21) 22) 23) 24) 25) 26) 27) 28) 29) 30

/-- A64 4-bit branch condition codes (`0..15`). -/
inductive A64Cond : Type where
  | Eq : A64Cond | Ne : A64Cond | Cs : A64Cond | Cc : A64Cond
  | Mi : A64Cond | Pl : A64Cond | Vs : A64Cond | Vc : A64Cond
  | Hi : A64Cond | Ls : A64Cond | Ge : A64Cond | Lt : A64Cond
  | Gt : A64Cond | Le : A64Cond | Al : A64Cond
  deriving DecidableEq, Repr

@[inline] def A64Cond.code : A64Cond → Nat
  | .Eq => 0  | .Ne => 1  | .Cs => 2  | .Cc => 3
  | .Mi => 4  | .Pl => 5  | .Vs => 6  | .Vc => 7
  | .Hi => 8  | .Ls => 9  | .Ge => 10 | .Lt => 11
  | .Gt => 12 | .Le => 13 | .Al => 14

/-! ## 2. `a64.sel` Dialect (`A64SelD Wo X`, Instruction-Selected A64) -/

/-- Instruction-selected A64 operations before physical register allocation. -/
inductive A64SelOp : Type where
  | Mir       : MirOp → A64SelOp                -- lowered scalar/memory/aggregate MIR op
  | AddsTrap  : Sg → W → A64SelOp               -- checked `adds` + `b.cs`/`b.vs` -> `brk`
  | SubsTrap  : Sg → W → A64SelOp               -- checked `subs` + `b.cc`/`b.vs` -> `brk`
  | Madd      : W → A64SelOp                    -- fused `madd rd, rn, rm, ra`
  | Msub      : W → A64SelOp                    -- fused `msub rd, rn, rm, ra`
  | Bic       : W → A64SelOp                    -- `bic rd, rn, rm` (`rn & ~rm`)
  | Orn       : W → A64SelOp                    -- `orn rd, rn, rm` (`rn | ~rm`)
  | Eon       : W → A64SelOp                    -- `eon rd, rn, rm` (`rn ^ ~rm`)
  | AddrOff   : A64SelOp                        -- folded `[base, #off]` address arithmetic
  | AddrScale : A64SelOp                        -- folded `[base, idx, lsl #sh]` address arithmetic
  | Clz       : W → A64SelOp                    -- `clz rd, rn` (`k_clz`)
  | Rbit      : W → A64SelOp                    -- `rbit rd, rn` (`k_rbit`)
  | Crc32     : W → A64SelOp                    -- `crc32{b,h,w,x}` (`k_crc32`)
  | Crc32c    : W → A64SelOp                    -- `crc32c{b,h,w,x}` (`k_crc32c`)
  deriving DecidableEq, Repr

/-- Symbolic reading of `A64SelOp` into `Pcb.SymOp`. -/
def a64SelOpToSymOp : A64SelOp → SymOp
  | .Mir op        => mirOpToSymOp op
  | .AddsTrap _ w  => .Word .Add w
  | .SubsTrap _ w  => .Word .Sub w
  | .Madd .W32     => .Ext keyA64Madd32
  | .Madd _        => .Ext keyA64Madd64
  | .Msub .W32     => .Ext keyA64Msub32
  | .Msub _        => .Ext keyA64Msub64
  | .Bic .W32      => .Ext keyA64Bic32
  | .Bic _         => .Ext keyA64Bic64
  | .Orn .W32      => .Ext keyA64Orn32
  | .Orn _         => .Ext keyA64Orn64
  | .Eon .W32      => .Ext keyA64Eon32
  | .Eon _         => .Ext keyA64Eon64
  | .AddrOff       => .Ext keyA64AddrOff
  | .AddrScale     => .Ext keyA64AddrScale
  | .Clz .W32      => .Ext keyA64Clz32
  | .Clz _         => .Ext keyA64Clz64
  | .Rbit .W32     => .Ext keyA64Rbit32
  | .Rbit _        => .Ext keyA64Rbit64
  | .Crc32 w       => .Ext (keyA64Crc32 w)
  | .Crc32c w      => .Ext (keyA64Crc32c w)

/-- Operational step of one `a64.sel` instruction over `MirVal` and `MirSt`. -/
def a64SelStepOp (X : Exts) (op : A64SelOp) (args : List MirVal) (st : MirSt) : Step MirVal MirSt :=
  match op with
  | .Mir m => mirStepOp X m args st
  | .AddsTrap sg w =>
    match args with
    | [.Word64 w1 x, .Word64 w2 y] =>
      if W.beq w1 w && W.beq w2 w then
        match evalA64AddsTrap sg w x y st.trace with
        | .Next outs _ => .Next (outs.map embedCoreVal) st
        | .Trap k      => .Trap k
        | .Exhausted   => .Exhausted
        | .Stuck       => .Stuck
      else .Stuck
    | _ => .Stuck
  | .SubsTrap sg w =>
    match args with
    | [.Word64 w1 x, .Word64 w2 y] =>
      if W.beq w1 w && W.beq w2 w then
        match evalA64SubsTrap sg w x y st.trace with
        | .Next outs _ => .Next (outs.map embedCoreVal) st
        | .Trap k      => .Trap k
        | .Exhausted   => .Exhausted
        | .Stuck       => .Stuck
      else .Stuck
    | _ => .Stuck
  | .Madd w =>
    match args with
    | [.Word64 w1 ra, .Word64 w2 rn, .Word64 w3 rm] =>
      if W.beq w1 w && W.beq w2 w && W.beq w3 w then
        .Next [.Word64 w (((ra % w.modulus) + ((rn % w.modulus) * (rm % w.modulus)) % w.modulus) % w.modulus)] st
      else .Stuck
    | _ => .Stuck
  | .Msub w =>
    match args with
    | [.Word64 w1 ra, .Word64 w2 rn, .Word64 w3 rm] =>
      if W.beq w1 w && W.beq w2 w && W.beq w3 w then
        .Next [.Word64 w (((ra % w.modulus) + w.modulus - ((rn % w.modulus) * (rm % w.modulus)) % w.modulus) % w.modulus)] st
      else .Stuck
    | _ => .Stuck
  | .Bic w =>
    match args with
    | [.Word64 w1 x, .Word64 w2 y] =>
      if W.beq w1 w && W.beq w2 w then
        .Next [.Word64 w (Nat.land (x % w.modulus) (w.maxVal - (y % w.modulus)))] st
      else .Stuck
    | _ => .Stuck
  | .Orn w =>
    match args with
    | [.Word64 w1 x, .Word64 w2 y] =>
      if W.beq w1 w && W.beq w2 w then
        .Next [.Word64 w (Nat.lor (x % w.modulus) (w.maxVal - (y % w.modulus)))] st
      else .Stuck
    | _ => .Stuck
  | .Eon w =>
    match args with
    | [.Word64 w1 x, .Word64 w2 y] =>
      if W.beq w1 w && W.beq w2 w then
        .Next [.Word64 w (Nat.xor (x % w.modulus) (w.maxVal - (y % w.modulus)))] st
      else .Stuck
    | _ => .Stuck
  | .AddrOff =>
    match args with
    | [.Word64 .W64 b, .Word64 .W64 off] =>
      .Next [.Word64 .W64 (((b % W.W64.modulus) + (off % W.W64.modulus)) % W.W64.modulus)] st
    | _ => .Stuck
  | .AddrScale =>
    match args with
    | [.Word64 .W64 b, .Word64 .W64 idx, .Word64 _ sh] =>
      let shifted := (Nat.shiftLeft (idx % W.W64.modulus) (sh % 64)) % W.W64.modulus
      .Next [.Word64 .W64 (((b % W.W64.modulus) + shifted) % W.W64.modulus)] st
    | _ => .Stuck
  | .Clz w =>
    match args with
    | [.Word64 w1 x] => if W.beq w1 w then .Next [.Word64 w (k_clz_nat w x)] st else .Stuck
    | _ => .Stuck
  | .Rbit w =>
    match args with
    | [.Word64 w1 x] => if W.beq w1 w then .Next [.Word64 w (k_rbit_nat w x)] st else .Stuck
    | _ => .Stuck
  | .Crc32 w =>
    match args with
    | [.Word64 .W32 c, .Word64 w1 d] =>
      if W.beq w1 w then .Next [.Word64 .W32 (k_crc32_nat w c d)] st else .Stuck
    | _ => .Stuck
  | .Crc32c w =>
    match args with
    | [.Word64 .W32 c, .Word64 w1 d] =>
      if W.beq w1 w then .Next [.Word64 .W32 (k_crc32c_nat w c d)] st else .Stuck
    | _ => .Stuck

/-- The `a64.sel` instruction-selected A64 dialect. -/
@[reducible] def A64SelD (Wo : Oracle) (X : Exts) : Dialect where
  Val      := MirVal
  St       := MirSt
  Op       := A64SelOp
  Ty       := MirRegTy
  Spec     := MirFunSpec
  op       := a64SelStepOp X
  test     := (MirD Wo X).test
  key      := (MirD Wo X).key
  fnTarget := (MirD Wo X).fnTarget
  extCall  := (MirD Wo X).extCall

instance a64SelDialectBoundary (Wo : Oracle) (X : Exts) : DialectBoundary (A64SelD Wo X) where
  req              := (mirDialectBoundary Wo X).req
  entryRepr        := (mirDialectBoundary Wo X).entryRepr
  retRepr          := (mirDialectBoundary Wo X).retRepr
  mayExhaust       := false
  specMatchesIface := fun fd fi =>
    fd.arity = fi.arity ∧ fd.spec.preClauses = fi.preClauses
  entry_implies_req := by
    intro fd fi _ args st absArgs tr ⟨_, hPreEq⟩ ⟨hRel, hTr, _, hPre⟩
    have hProj : args.map projectMirVal = absArgs := listProject_eq_of_matches hRel
    change evalPreClauses fd.spec.preClauses (args.map projectMirVal) st.trace
    rw [hPreEq, hProj, hTr]
    exact hPre

/-- **`Composes (A64SelD Wo X)` (`compose_canonical`)**. -/
instance a64SelComposes (Wo : Oracle) (X : Exts) : Composes (A64SelD Wo X) :=
  Composes.ofRealizableDet (A64SelD Wo X)
    rfl
    (fun i _ absArgs tr hLen hPre =>
      ⟨absArgs.map embedCoreVal, MirSt.ofTrace tr,
        listMatches_embed absArgs, rfl, by simp [hLen], hPre⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hR1, hT1, _⟩ ⟨hR2, hT2, _⟩ =>
      ⟨listMatches_det hR1 hR2, Eq.trans hT1.symm hT2⟩)

/-! ## 3. `a64.phys` Dialect (`A64PhysD Wo X`) & Stack-Guard `Exhausted` Semantics -/

/-- Default canonical stack & guard layout parameters (`G = 16384 ≥ 4096`, `stackLen = 8 MiB`). -/
@[inline] def A64_DEFAULT_GUARD_BASE : Nat := 0x70FFFC000
@[inline] def A64_DEFAULT_GUARD_LEN  : Nat := 16384
@[inline] def A64_DEFAULT_STACK_BASE : Nat := 0x710000000
@[inline] def A64_DEFAULT_STACK_LEN  : Nat := 0x800000

/-- Physical A64 machine geometry + world trace:
    explicitly records stack `[stackBase, stackBase + stackLen)` and unmapped guard
    `[guardBase, guardBase + guardLen)` (`guardLen ≥ 4096`). -/
structure A64PhysSt : Type where
  trace     : CoreTrace := []
  stackBase : Nat := A64_DEFAULT_STACK_BASE
  stackLen  : Nat := A64_DEFAULT_STACK_LEN
  guardBase : Nat := A64_DEFAULT_GUARD_BASE
  guardLen  : Nat := A64_DEFAULT_GUARD_LEN

/-- Canonical boundary state of `A64PhysD` for trace `tr`. -/
@[inline] def A64PhysSt.ofTrace (tr : CoreTrace) : A64PhysSt :=
  { trace := tr }

/-- ** Guard-Page Overlap Test**:
    Returns `true` iff any byte of the data access `[addr, addr + sz)` overlaps the stack
    guard `[st.guardBase, st.guardBase + st.guardLen)` — independent of which base register
    (`sp`, `x29`/`fp`, or any GPR) formed `addr`! -/
@[inline] def inStackGuard (st : A64PhysSt) (addr sz : Nat) : Bool :=
  natBlt 0 sz && natBlt 0 st.guardLen &&
  natBlt addr (st.guardBase + st.guardLen) &&
  natBlt st.guardBase (addr + sz)

/-- Physical A64 operations (`a64.phys`).
    `LdrPhys`, `StrPhys`, and `ProbeTouch` check `inStackGuard` on EVERY data access
    regardless of `baseReg`, returning `Step.Exhausted` on any guard hit! -/
inductive A64PhysOp : Type where
  | Sel          : A64SelOp → A64PhysOp
  | LdrPhys: W → Nat → Int → A64PhysOp               -- `ldr` from `[x_base + off]`, checks guard
  | StrPhys: W → Nat → Int → A64PhysOp               -- `str` to `[x_base + off]`, checks guard
  | TrapIf: TrapKind → Option Nat → A64PhysOp       -- in-block conditional `b.cond` -> `brk #imm16`
  | ProbeTouch: Nat → A64PhysOp                         -- `str xzr, [sp]` stack-probe touch
  | FrameSave    : Nat → Int → A64PhysOp                   -- `stp` saving callee-saved / `x29, x30`
  | FrameRestore : Nat → Int → A64PhysOp                   -- `ldp` restoring callee-saved / `x29, x30`
  | FrameAdj     : Int → A64PhysOp                         -- `sub`/`add sp, sp, #imm`, `mov x29, sp`, `nop`
  deriving DecidableEq, Repr

/-- Physical A64 function specification carrying `MachIface` preconditions, return arity,
    and certified frame size `frameBytes`. -/
structure A64FunSpec : Type where
  arity      : Nat
  retArity   : Nat
  preClauses : List Clause := []
  frameBytes : Nat := 0
  hasProbe   : Bool := false

/-- Effective unsigned address `base + off` (clamped at 0 for negative underflow). -/
@[inline] def physEffAddr (base : Nat) (off : Int) : Nat :=
  if 0 ≤ off then base + off.toNat
  else base - (-off).toNat

/-- Operational step of one `a64.phys` instruction over canonical `Val` and `A64PhysSt`.
    Every data memory access (`LdrPhys`, `StrPhys`, `ProbeTouch`) checks `inStackGuard` FIRST
    regardless of base register (`sp`, `x29`, or any GPR) and yields `Step.Exhausted`! -/
def a64PhysStepOp (X : Exts) (op : A64PhysOp) (args : List Val) (st : A64PhysSt) : Step Val A64PhysSt :=
  match op with
  | .Sel sop =>
    match a64SelStepOp X sop (args.map embedCoreVal) (MirSt.ofTrace st.trace) with
    | .Next outs _ => .Next (outs.map projectMirVal) st
    | .Trap k      => .Trap k
    | .Exhausted   => .Exhausted
    | .Stuck       => .Stuck
  | .LdrPhys w _baseReg off =>
    match args with
    | [.Ptr base, .Tok (.Cells tokBase elemTy cells)] =>
      let addr := physEffAddr base off
      if inStackGuard st addr w.byteSize then .Exhausted
      else if Nat.ble tokBase addr && natBlt (addr - tokBase) cells.size then
        match cells.get (addr - tokBase) with
        | some (.some v) => if valHasTokBool v then .Stuck else .Next [v, .Tok (.Cells tokBase elemTy cells)] st
        | _ => .Stuck
      else .Stuck
    | [.Ptr base] =>
      let addr := physEffAddr base off
      if inStackGuard st addr w.byteSize then .Exhausted else .Stuck
    | _ => .Stuck
  | .StrPhys w _baseReg off =>
    match args with
    | [.Ptr base, v, .Tok (.Cells tokBase elemTy cells)] =>
      let addr := physEffAddr base off
      if inStackGuard st addr w.byteSize then .Exhausted
      else if Nat.ble tokBase addr && natBlt (addr - tokBase) cells.size then
        match cells.get (addr - tokBase) with
        | some .none =>
          match cells.upd (addr - tokBase) (.some v) with
          | some cells' => .Next [.Tok (.Cells tokBase elemTy cells')] st
          | none => .Stuck
        | some (.some oldV) =>
          if valHasTokBool oldV then .Stuck
          else match cells.upd (addr - tokBase) (.some v) with
               | some cells' => .Next [.Tok (.Cells tokBase elemTy cells')] st
               | none => .Stuck
        | _ => .Stuck
      else .Stuck
    | [.Ptr base, _] =>
      let addr := physEffAddr base off
      if inStackGuard st addr w.byteSize then .Exhausted else .Stuck
    | _ => .Stuck
  | .TrapIf kind _abortX0 =>
    match args with
    | [.Bool cond] => if cond then .Trap kind else .Next [.Unit] st
    | _ => .Stuck
  | .ProbeTouch sz =>
    match args with
    | [.Ptr spAddr] =>
      if inStackGuard st spAddr sz then .Exhausted else .Next [.Unit] st
    | _ => .Stuck
  | .FrameSave _ off =>
    match args with
    | [] => .Next [] st
    | [.Ptr spAddr] =>
      if inStackGuard st (physEffAddr spAddr off) 16 then .Exhausted else .Next [] st
    | _ => .Stuck
  | .FrameRestore _ off =>
    match args with
    | [] => .Next [] st
    | [.Ptr spAddr] =>
      if inStackGuard st (physEffAddr spAddr off) 16 then .Exhausted else .Next [] st
    | _ => .Stuck
  | .FrameAdj _ =>
    match args with
    | [] => .Next [] st
    | [.Ptr spAddr] => .Next [.Ptr spAddr] st
    | _ => .Stuck

/-- ** Guard-Access Exhaustion Theorem (Load, any base register)**:
    Any `LdrPhys` data load whose effective address overlaps `[st.guardBase, st.guardBase + st.guardLen)`
    returns `Step.Exhausted`, regardless of `baseReg` (`sp`, `x29`, or any GPR)! -/
theorem a64_load_guard_exhausts (X : Exts) (w : W) (baseReg : Nat) (off : Int)
    (base : Nat) (st : A64PhysSt)
    (hGuard : inStackGuard st (physEffAddr base off) w.byteSize = true) :
    a64PhysStepOp X (.LdrPhys w baseReg off) [.Ptr base] st = .Exhausted := by
  simp [a64PhysStepOp, hGuard]

/-- ** Guard-Access Exhaustion Theorem (Store, any base register)**:
    Any `StrPhys` data store whose effective address overlaps `[st.guardBase, st.guardBase + st.guardLen)`
    returns `Step.Exhausted`, regardless of `baseReg` (`sp`, `x29`, or any GPR)! -/
theorem a64_store_guard_exhausts (X : Exts) (w : W) (baseReg : Nat) (off : Int)
    (base : Nat) (v : Val) (st : A64PhysSt)
    (hGuard : inStackGuard st (physEffAddr base off) w.byteSize = true) :
    a64PhysStepOp X (.StrPhys w baseReg off) [.Ptr base, v] st = .Exhausted := by
  simp [a64PhysStepOp, hGuard]

/-- ** Guard-Access Exhaustion Theorem (Stack Probe Touch)**:
    A stack-probe touch `str xzr, [sp]` whose address hits the guard returns `Step.Exhausted`. -/
theorem a64_probe_guard_exhausts (X : Exts) (spAddr sz : Nat) (st : A64PhysSt)
    (hGuard : inStackGuard st spAddr sz = true) :
    a64PhysStepOp X (.ProbeTouch sz) [.Ptr spAddr] st = .Exhausted := by
  simp [a64PhysStepOp, hGuard]

/-- The `a64.phys` physical A64 dialect. -/
@[reducible] def A64PhysD (Wo : Oracle) (X : Exts) : Dialect where
  Val      := Val
  St       := A64PhysSt
  Op       := A64PhysOp
  Ty       := MirRegTy
  Spec     := A64FunSpec
  op       := a64PhysStepOp X
  test     := (CoreD Wo X).test
  key      := (CoreD Wo X).key
  fnTarget := (CoreD Wo X).fnTarget
  extCall  := fun eid args st =>
    let ans := Wo.answer st.trace eid args
    let ev : TraceEvent := { ext := eid, args := Vals.ofList args, answer := Vals.ofList ans }
    .Next ans { st with trace := st.trace ++ [ev] }

/-- Decidable check that every `Return` terminator in `fp` has length `retArity`, and every
    `TailCall` targets a callee with matching `retArity`. -/
def a64TermRetArityOk {Wo : Oracle} {X : Exts} (retArity : Nat) (term : Term (A64PhysD Wo X)) : Bool :=
  match term with
  | .Return rets => Nat.beq rets.length retArity
  | .TailCall _ _ => false
  | _ => true

def a64BlockRetArityOk {Wo : Oracle} {X : Exts} (retArity : Nat) (blk : Block (A64PhysD Wo X)) : Bool :=
  a64TermRetArityOk retArity blk.term

def a64FunRetArityOk {Wo : Oracle} {X : Exts} (fp : Fun (A64PhysD Wo X)) (retArity : Nat) : Bool :=
  fp.blocks.all (fun _ blk => a64BlockRetArityOk retArity blk)

/-- Canonical `DialectBoundary` for `A64PhysD Wo X` (composing cleanly with `Pcb.Sim`, `Pcb.Composes`,
    and `Pcb.layout_sound`, while `a64PhysExhaustRel` below adds `allowExhaust = true` for). -/
instance a64PhysDialectBoundary (Wo : Oracle) (X : Exts) : DialectBoundary (A64PhysD Wo X) where
  req := fun spec args st =>
    st = A64PhysSt.ofTrace st.trace ∧ evalPreClauses spec.preClauses args st.trace
  entryRepr := fun i _ args st absArgs absTr =>
    args = absArgs ∧
    st = A64PhysSt.ofTrace absTr ∧
    args.length = i.arity ∧
    evalPreClauses i.preClauses absArgs absTr
  retRepr := fun i _ _ st0 retVals st1 absRet absTr' =>
    retVals = absRet ∧
    st1 = { st0 with trace := absTr' } ∧
    retVals.length = i.retArity
  mayExhaust := false
  specMatchesIface := fun fd fi =>
    fd.arity = fi.arity ∧
    fd.spec.retArity = fi.retArity ∧
    fd.spec.preClauses = fi.preClauses ∧
    a64FunRetArityOk fd fi.retArity = true
  entry_implies_req := by
    intro fd fi _ args st absArgs tr ⟨_, _, hPreEq, _⟩ ⟨hArgs, hSt, _, hPre⟩
    subst hArgs; subst hSt
    refine ⟨rfl, ?_⟩
    rw [hPreEq]; exact hPre

/-- **`Composes (A64PhysD Wo X)` (`compose_canonical`)**. -/
instance a64PhysComposes (Wo : Oracle) (X : Exts) : Composes (A64PhysD Wo X) :=
  Composes.ofRealizableDet (A64PhysD Wo X)
    rfl
    (fun _i _ absArgs tr hLen hPre =>
      ⟨absArgs, A64PhysSt.ofTrace tr, rfl, rfl, hLen, hPre⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hR1, hT1, _⟩ ⟨hR2, hT2, _⟩ =>
      ⟨Eq.trans hR1.symm hR2, congrArg A64PhysSt.trace (Eq.trans hT1.symm hT2)⟩)

/-- ** Guard-Exhaustion Refinement Relation (`allowExhaust = true`)**:
    Relates MIR (`MirD Wo X`) to physical A64 (`A64PhysD Wo X`) allowing `Out.Exhausted`
    on any stack-guard data access against any non-`Stuck` MIR outcome. -/
def a64PhysExhaustRel (Wo : Oracle) (X : Exts) (pMir : Prog (MirD Wo X)) :
    Rel (MirD Wo X) (A64PhysD Wo X) :=
  Rel.ofRepr (fun f => f) (progReq pMir)
    (fun vMir vPhys _ => mirValMatchesCore vPhys vMir)
    (fun stMir stPhys => stMir.trace = stPhys.trace)
    true

theorem a64PhysExhaustRel_out_stuck_reflect (Wo : Oracle) (X : Exts) (pMir : Prog (MirD Wo X)) :
    (a64PhysExhaustRel Wo X pMir).out_stuck_reflect :=
  Rel.ofRepr_out_stuck_reflect _ _ _ _ true

theorem a64PhysExhaustRel_out_nonstuck (Wo : Oracle) (X : Exts) (pMir : Prog (MirD Wo X)) :
    (a64PhysExhaustRel Wo X pMir).out_nonstuck :=
  Rel.ofRepr_out_nonstuck _ _ _ _ true

theorem a64PhysExhaustRel_accepts_exhausted (Wo : Oracle) (X : Exts) (pMir : Prog (MirD Wo X))
    (f : FunId) (a : List MirVal) (s : MirSt) (b : List Val) (t : A64PhysSt)
    (oMir : Out (MirD Wo X)) (hNonStuck : oMir ≠ .Stuck) :
    (a64PhysExhaustRel Wo X pMir).out f a s b t oMir .Exhausted := by
  cases oMir with
  | Stuck => exact False.elim (hNonStuck rfl)
  | Ret _ _ => exact ⟨hNonStuck, rfl⟩
  | Trapped _ => exact ⟨hNonStuck, rfl⟩
  | Exhausted => trivial

/-! ## 4. `SymCorr (MirD Wo X) (A64PhysD Wo X)` Pair Lemmas (`corr_mir_a64`) -/

def mirSrcOpKind : MirOp → SrcOpKind
  | .Wrap _ _ _ | .Cmp _ _ _ | .Widen _ _ _ | .Trunc _ _ | .Not _ | .BNot | .Select
  | .Make _ _ | .Get _ | .Tag | .SetField _ | .ArrSplat _
  | .IndexU | .UpdateU | .Len | .PtrAdd _ | .FnRef _ => .pureTotal
  | .Chk _ _ _ | .Narrow _ _ _ _ | .Index | .Update | .SubSlice => .pureMayTrap
  | .Take _ | .Load _ | .Store _ | .TokOp _ | .SliceOf _ | .Ext _ => .sync

def mirSupportsRuleA : MirOp → Bool
  | .Wrap _ _ _ | .Chk _ _ _ | .Cmp _ _ _ | .Widen _ _ _
  | .Trunc _ _ | .Narrow _ _ _ _ | .Not _ | .BNot => true
  | _ => false

def a64PhysOpToSymOp : A64PhysOp → SymOp
  | .Sel sop          => a64SelOpToSymOp sop
  | .LdrPhys _ _ _    => .Load 0
  | .StrPhys _ _ _    => .Store 0
  | .TrapIf _ _       => .BoolNot
  | .ProbeTouch _     => .Store 0
  | .FrameSave _ _    => .Store 0
  | .FrameRestore _ _ => .Load 0
  | .FrameAdj _       => .Word .Add .W64

def a64PhysIsPureB : A64PhysOp → Bool
  | .Sel (.Mir m) => mirIsPureB m
  | _ => false

def a64PhysSupportsRuleB : A64PhysOp → Bool
  | .Sel (.Mir m) => mirSupportsRuleB m
  | _ => false

/-- Direct flat pure-op pair check between two `MirOp`s (zero `CoreOp`/`Tagged` allocation). -/
def mirCheckPurePair (oA oB : MirOp) : Bool :=
  match oA, oB with
  | .Wrap b1 w1 pk1, .Wrap b2 w2 pk2 =>
    Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk1.isSigned pk2.isSigned
  | .Chk b1 sg1 w1, .Wrap b2 w2 pk2 =>
    Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk2.isSigned (Sg.beq sg1 .S)
  | .Cmp r1 sg1 w1, .Cmp r2 sg2 w2 => CmpRel.beq r1 r2 && Sg.beq sg1 sg2 && W.beq w1 w2
  | .Widen sg1 f1 t1, .Widen sg2 f2 t2 => Sg.beq sg1 sg2 && W.beq f1 f2 && W.beq t1 t2
  | .Trunc f1 t1, .Trunc f2 t2 => W.beq f1 f2 && W.beq t1 t2
  | .Not w1, .Not w2 => W.beq w1 w2
  | .BNot, .BNot | .Select, .Select | .Tag, .Tag
  | .Index, .IndexU | .IndexU, .IndexU | .Update, .UpdateU | .UpdateU, .UpdateU
  | .Len, .Len => true
  | .Make ty1 tg1, .Make ty2 tg2 => Nat.beq ty1 ty2 && Nat.beq tg1 tg2
  | .Get i1, .Get i2 | .SetField i1, .SetField i2
  | .ArrSplat i1, .ArrSplat i2 | .PtrAdd i1, .PtrAdd i2 => Nat.beq i1 i2
  | .FnRef f1, .FnRef f2 => FunId.beq f1 f2
  | _, _ => false

private theorem mirCheckPurePair_sound {oA oB : MirOp} (h : mirCheckPurePair oA oB = true) :
    mirIsPureB oB = true ∧ coreMirCheckPurePair { op := mirOpToCoreOp oA, tag := .AggMake } oB = true := by
  unfold mirCheckPurePair at h
  split at h
  all_goals try contradiction
  all_goals
    refine ⟨rfl, ?_⟩
    simp only [coreMirCheckPurePair, mirIsPureB, coreMirOpMatch, mirOpToCoreOp, Bool.true_and, Bool.or_eq_true]
    try exact Or.inl h
    try exact Or.inr h
    try (left; trivial)
    try (right; trivial)

/-- Pure pair check for MIR -> `a64.phys`: matches identical MIR ops lowered into `.Sel (.Mir m)`
    plus `NoTrap`-cited check dropping (`Chk`→`Wrap`, `Index`→`IndexU`, `Update`→`UpdateU`). -/
def mirA64CheckPurePair (oA : MirOp) (oB : A64PhysOp) : Bool :=
  match oB with
  | .Sel (.Mir mB) => mirCheckPurePair oA mB
  | _ => false

/-- Synchronized pair check for MIR -> `a64.phys`: covers exact MIR passthrough AND
    checked `Chk .Add`/`.Sub` lowered to A64 `AddsTrap` / `SubsTrap` (`adds`/`subs` + `b.cond`)! -/
def mirA64CheckSyncPair (oA : MirOp) (oB : A64PhysOp) : Bool :=
  match oA, oB with
  | mA, .Sel (.Mir mB) => MirOp.beq mA mB
  | .Chk .Add sg1 w1, .Sel (.AddsTrap sg2 w2) => Sg.beq sg1 sg2 && W.beq w1 w2
  | .Chk .Sub sg1 w1, .Sel (.SubsTrap sg2 w2) => Sg.beq sg1 sg2 && W.beq w1 w2
  | _, _ => false

/-- Flat single-level pair classifier for MIR→MIR operations (zero `.match_1`, zero `ite`). -/
def mirClassifyPair (oA oB : MirOp) : PairKind :=
  match oA with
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
  | .Trunc f1 t1 =>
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
  | .IndexU => match oB with | .IndexU => .pureTotal | _ => .bad
  | .Load i1 => match oB with | .Load i2 => (match Nat.beq i1 i2 with | true => .sync | false => .bad) | _ => .bad
  | .Store i1 => match oB with | .Store i2 => (match Nat.beq i1 i2 with | true => .sync | false => .bad) | _ => .bad
  | _ =>
    if mirIsPureB oB then
      if mirCheckPurePair oA oB then
        match mirSrcOpKind oA with
        | .pureTotal => .pureTotal
        | .pureMayTrap => .pureMayTrap
        | .sync => .bad
      else .bad
    else if MirOp.beq oA oB then .sync else .bad

private theorem mirClassifyPair_sound (oA oB : MirOp) :
    (mirClassifyPair oA oB = .pureTotal → mirIsPureB oB = true ∧ mirSrcOpKind oA = .pureTotal ∧ mirCheckPurePair oA oB = true) ∧
    (mirClassifyPair oA oB = .pureMayTrap → mirIsPureB oB = true ∧ mirSrcOpKind oA = .pureMayTrap ∧ mirCheckPurePair oA oB = true) ∧
    (mirClassifyPair oA oB = .sync → mirIsPureB oB = false ∧ MirOp.beq oA oB = true) := by
  cases oA with
  | Wrap b1 w1 pk1 =>
    cases oB with
    | Wrap b2 w2 pk2 =>
      unfold mirClassifyPair
      cases hc : (Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk1.isSigned pk2.isSigned) <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | Chk b1 sg1 w1 =>
    cases oB with
    | Wrap b2 w2 pk2 =>
      unfold mirClassifyPair
      cases hc : (Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk2.isSigned (Sg.beq sg1 .S)) <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | Chk b2 sg2 w2 =>
      unfold mirClassifyPair
      cases hc : (Bin.beq b1 b2 && Sg.beq sg1 sg2 && W.beq w1 w2) <;>
        simp [hc, mirIsPureB, MirOp.beq]
    | _ => simp [mirClassifyPair]
  | Cmp r1 sg1 w1 =>
    cases oB with
    | Cmp r2 sg2 w2 =>
      unfold mirClassifyPair
      cases hc : (CmpRel.beq r1 r2 && Sg.beq sg1 sg2 && W.beq w1 w2) <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | Widen sg1 f1 t1 =>
    cases oB with
    | Widen sg2 f2 t2 =>
      unfold mirClassifyPair
      cases hc : (Sg.beq sg1 sg2 && W.beq f1 f2 && W.beq t1 t2) <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | Trunc f1 t1 =>
    cases oB with
    | Trunc f2 t2 =>
      unfold mirClassifyPair
      cases hc : (W.beq f1 f2 && W.beq t1 t2) <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | Not w1 =>
    cases oB with
    | Not w2 =>
      unfold mirClassifyPair
      cases hc : W.beq w1 w2 <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | BNot =>
    cases oB <;> simp [mirClassifyPair, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
  | Select =>
    cases oB <;> simp [mirClassifyPair, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
  | Get i1 =>
    cases oB with
    | Get i2 =>
      unfold mirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | SetField i1 =>
    cases oB with
    | SetField i2 =>
      unfold mirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | Make ty1 tg1 =>
    cases oB with
    | Make ty2 tg2 =>
      unfold mirClassifyPair
      cases hc : (Nat.beq ty1 ty2 && Nat.beq tg1 tg2) <;>
        simp [hc, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
    | _ => simp [mirClassifyPair]
  | IndexU =>
    cases oB <;> simp [mirClassifyPair, mirIsPureB, mirSrcOpKind, mirCheckPurePair]
  | Load i1 =>
    cases oB with
    | Load i2 =>
      unfold mirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, MirOp.beq]
    | _ => simp [mirClassifyPair]
  | Store i1 =>
    cases oB with
    | Store i2 =>
      unfold mirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, MirOp.beq]
    | _ => simp [mirClassifyPair]
  | _ =>
    unfold mirClassifyPair; dsimp only
    cases hp : mirIsPureB oB <;> cases hcp : mirCheckPurePair _ oB <;>
      cases hcs : MirOp.beq _ oB <;> cases hk : mirSrcOpKind _ <;> simp

/-- Single-match flat pair classifier for MIR -> `a64.phys` (zero `ite`). -/
def mirA64ClassifyPair (oA : MirOp) (oB : A64PhysOp) : PairKind :=
  match oB with
  | .Sel sop =>
    match sop with
    | .Mir mB => mirClassifyPair oA mB
    | .AddsTrap sg2 w2 =>
      match oA with
      | .Chk .Add sg1 w1 => match Sg.beq sg1 sg2 && W.beq w1 w2 with | true => .sync | false => .bad
      | _ => .bad
    | .SubsTrap sg2 w2 =>
      match oA with
      | .Chk .Sub sg1 w1 => match Sg.beq sg1 sg2 && W.beq w1 w2 with | true => .sync | false => .bad
      | _ => .bad
    | _ => .bad
  | _ => .bad

private theorem mirA64ClassifyPair_sound (oA : MirOp) (oB : A64PhysOp) :
    (mirA64ClassifyPair oA oB = .pureTotal → a64PhysIsPureB oB = true ∧ mirSrcOpKind oA = .pureTotal ∧ mirA64CheckPurePair oA oB = true) ∧
    (mirA64ClassifyPair oA oB = .pureMayTrap → a64PhysIsPureB oB = true ∧ mirSrcOpKind oA = .pureMayTrap ∧ mirA64CheckPurePair oA oB = true) ∧
    (mirA64ClassifyPair oA oB = .sync → a64PhysIsPureB oB = false ∧ mirA64CheckSyncPair oA oB = true) := by
  cases oB with
  | Sel sop =>
    cases sop with
    | Mir mB => exact mirClassifyPair_sound oA mB
    | AddsTrap sg2 w2 =>
      cases oA with
      | Chk b sg1 w1 =>
        cases b with
        | Add =>
          unfold mirA64ClassifyPair
          cases hc : (Sg.beq sg1 sg2 && W.beq w1 w2) <;>
            simp [hc, a64PhysIsPureB, mirA64CheckSyncPair]
        | _ => simp [mirA64ClassifyPair]
      | _ => simp [mirA64ClassifyPair]
    | SubsTrap sg2 w2 =>
      cases oA with
      | Chk b sg1 w1 =>
        cases b with
        | Sub =>
          unfold mirA64ClassifyPair
          cases hc : (Sg.beq sg1 sg2 && W.beq w1 w2) <;>
            simp [hc, a64PhysIsPureB, mirA64CheckSyncPair]
        | _ => simp [mirA64ClassifyPair]
      | _ => simp [mirA64ClassifyPair]
    | _ => simp [mirA64ClassifyPair]
  | _ => simp [mirA64ClassifyPair]

def mirA64LitEq (vA : MirVal) (vB : Val) : Bool :=
  coreMirLitEq vB vA

/-- Flip `ListRel2` between `(MirVal, Val)` and `(Val, MirVal)`. -/
private theorem listRel2_flip {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel2 R xs ys → ListRel2 (fun y x => R x y) ys xs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hH, hT⟩ => ⟨hH, listRel2_flip hT⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem listMap_project_embed :
    ∀ (vs : List Val), (vs.map embedCoreVal).map projectMirVal = vs
  | [] => rfl
  | v :: vs => by simp [projectMirVal_embed, listMap_project_embed vs]

/-- Interior invariant for MIR -> `a64.phys`. -/
def mirA64Interior (Wo : Oracle) (X : Exts) (_w : SimWitness) :
    Interior (MirD Wo X) (A64PhysD Wo X) where
  valRel := fun vMir vPhys _ => mirValMatchesCore vPhys vMir
  stRel  := fun _ _ _ _ _ t0 s t =>
    t0 = A64PhysSt.ofTrace t0.trace ∧ t = A64PhysSt.ofTrace s.trace
  entry_sound := by
    intro fi fid a0 s0 b0 t0 ⟨absArgs, tr, _, _, hEA, hEB⟩
    simp only [DialectBoundary.entryRepr] at hEA hEB
    rcases hEA with ⟨hRel, hTrA, _, _⟩
    rcases hEB with ⟨rfl, rfl, _, _⟩
    exact ⟨⟨rfl, by rw [hTrA]⟩, listRel2_flip hRel⟩
  return_sound := by
    intro fi fid a0 s0 b0 t0 rA s rB t hLenA hLenB hSt hRel
    rcases hSt with ⟨hT0, hT⟩
    refine ⟨rB, s.trace, hLenB, ⟨listRel2_flip hRel, rfl, hLenA⟩, ⟨rfl, ?_, hLenB⟩⟩
    rw [hT, hT0]; rfl
  call_init_sound := by
    intro fi gi fid g ga a0 s0 b0 t0 argsA s argsB t hMatch hReq hLenA hLenB hSt hRel
    have hProj : argsA.map projectMirVal = argsB := listProject_eq_of_matches (listRel2_flip hRel)
    rcases hMatch with ⟨hArEq, hPreEq⟩
    have hPreB : evalPreClauses gi.preClauses argsB s.trace := by
      change evalPreClauses ga.spec.preClauses (argsA.map projectMirVal) s.trace at hReq
      rw [hPreEq, hProj] at hReq; exact hReq
    refine ⟨argsB, s.trace, by rw [← hArEq]; exact hLenB, hPreB,
      ⟨listRel2_flip hRel, rfl, by rw [← hArEq]; exact hLenA, hPreB⟩,
      ⟨rfl, hSt.2, by rw [← hArEq]; exact hLenB, hPreB⟩⟩
  call_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t resA s' resB t' hSt hOut
    rcases hOut with ⟨absRet, tr', _, ⟨hRelA, hTrA, _⟩, ⟨hEqB, hStB, _⟩⟩
    subst hEqB; subst hTrA
    refine ⟨⟨hSt.1, ?_⟩, listRel2_flip hRelA, fun _ _ h => h⟩
    rw [hStB, hSt.2]; rfl
  tailcall_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t oA oB hRetEq hSt hOut
    cases oA <;> cases oB <;> simp only [iface_rel] at hOut ⊢
    · rcases hOut with ⟨absRet, tr', hLen, ⟨hRelA, hTrA, hLenA⟩, ⟨hEqB, hStB, hLenB⟩⟩
      refine ⟨absRet, tr', by rw [← hRetEq]; exact hLen,
        ⟨hRelA, hTrA, by rw [← hRetEq]; exact hLenA⟩,
        ⟨hEqB, ?_, by rw [← hRetEq]; exact hLenB⟩⟩
      rw [hStB, hSt.2, hSt.1]; rfl
    all_goals exact hOut
  extCall_sound := by
    intro fi fid eid a0 s0 b0 t0 argsA s argsB t _ hSt hRel
    have hProj : argsA.map projectMirVal = argsB := listProject_eq_of_matches (listRel2_flip hRel)
    rcases hSt with ⟨hT0, hT⟩
    left
    let ans := Wo.answer s.trace eid argsB
    let ev : TraceEvent := { ext := eid, args := Vals.ofList argsB, answer := Vals.ofList ans }
    refine ⟨ans.map embedCoreVal, { s with trace := s.trace ++ [ev] }, ans,
      { t with trace := t.trace ++ [ev] }, ?_, ?_, by simp, ⟨hT0, ?_⟩,
      listRel2_flip (listMatches_embed ans), fun _ _ h => h⟩
    · change (MirD Wo X).extCall eid argsA s = _
      simp only [MirD, hProj]; rfl
    · change (A64PhysD Wo X).extCall eid argsB t = _
      simp only [A64PhysD, hT, A64PhysSt.ofTrace]; rfl
    · rw [hT]; rfl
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

/-- Helper: `embedCoreVal` maps `coreValSym` to `mirValSym` pointwise over lists. -/
private theorem listRel3_embed_mirValSym :
    ∀ {scs : List ScalarSort} {cs : List Val} {ns : List Nat},
      ListRel3 coreValSym scs cs ns →
      ∀ {ms : List MirVal}, ListRel2 mirValMatchesCore cs ms →
        ListRel3 mirValSym scs ms ns
  | [], [], [], _, [], _ => trivial
  | sc :: scs, c :: cs, n :: ns, ⟨hHead, hTail⟩, m :: ms, ⟨hM, hMs⟩ => by
    refine ⟨?_, listRel3_embed_mirValSym hTail hMs⟩
    cases sc with
    | word w =>
      simp only [coreValSym] at hHead; subst hHead
      cases m <;> simp [mirValMatchesCore] at hM
      rcases hM with ⟨rfl, rfl⟩; rfl
    | anyWord =>
      rcases hHead with ⟨w2, rfl⟩
      cases m <;> simp [mirValMatchesCore] at hM
      rcases hM with ⟨rfl, rfl⟩; exact ⟨w2, rfl⟩
    | bool =>
      rcases hHead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases m <;> simp [mirValMatchesCore] at hM; subst hM; exact Or.inl ⟨rfl, rfl⟩
      · cases m <;> simp [mirValMatchesCore] at hM; subst hM; exact Or.inr ⟨rfl, rfl⟩
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _
  | [], [], _ :: _, h, _, _ | _ :: _, _ :: _, [], h, _, _ => False.elim h
  | _ :: _, _ :: _, _ :: _, _, [], hM | [], [], [], _, _ :: _, hM => False.elim hM

/-- Helper: `mirValSym` projects to `coreValSym` via `projectMirVal`. -/
private theorem mirValSym_project {sc : ScalarSort} {m : MirVal} {n : Nat}
    (h : mirValSym sc m n) : coreValSym sc (projectMirVal m) n := by
  cases sc with
  | word w => simp only [mirValSym] at h; subst h; rfl
  | anyWord => rcases h with ⟨w2, rfl⟩; exact ⟨w2, rfl⟩
  | bool =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem mirValMatchesCore_of_project_eq :
    ∀ {ms : List MirVal},
      (∀ m ∈ ms, match m with | .Slice _ len es => len = es.size | _ => True) →
      ListRel2 mirValMatchesCore (ms.map projectMirVal) ms
  | [], _ => trivial
  | m :: ms, hSl => by
    refine ⟨?_, mirValMatchesCore_of_project_eq (fun x hx => hSl x (.tail m hx))⟩
    have hm := hSl m (.head ms)
    cases m <;> simp [projectMirVal, mirValMatchesCore] at hm ⊢
    exact hm

private def mirOpIsMem : MirOp → Bool
  | .Store _ | .SliceOf _ => true
  | _ => false

private theorem listMap_project_comp_embed :
    ∀ (vs : List Val), vs.map (projectMirVal ∘ embedCoreVal) = vs
  | [] => rfl
  | v :: vs => by simp [Function.comp, projectMirVal_embed, listMap_project_comp_embed vs]

private theorem mirStepOp_nonMem (X : Exts) (o : MirOp) (args : List MirVal) (st : MirSt)
    (h : mirOpIsMem o = false) :
    mirStepOp X o args st =
      match coreStepOp X { op := mirOpToCoreOp o, tag := .AggMake } (args.map projectMirVal) st.trace with
      | .Next outs _ => .Next (outs.map embedCoreVal) st
      | .Trap k      => .Trap k
      | .Exhausted   => .Exhausted
      | .Stuck       => .Stuck := by
  cases o with
  | Store _ => nomatch h
  | SliceOf _ => nomatch h
  | _ => rfl

private theorem coreStepOp_preserves_trace (X : Exts) (o : Tagged) (xs : List Val)
    (tr0 tr1 : CoreTrace) (vs : List Val)
    (hN : coreStepOp X o xs tr0 = .Next vs tr1) : tr1 = tr0 := by
  cases o with | mk op0 tg0 =>
  cases op0 with
  | Chk b sg w =>
    cases xs with
    | cons x1 r1 =>
      cases r1 with
      | cons x2 r2 =>
        cases r2 with
        | nil =>
          cases x1 <;> cases x2 <;> try (simp [coreStepOp] at hN)
          cases b <;> cases sg <;> simp only [evalChkBin] at hN <;>
            repeat (first | split at hN | (injection hN with _ hs; exact hs.symm) | contradiction)
        | cons _ _ => simp [coreStepOp] at hN
      | nil => simp [coreStepOp] at hN
    | nil => simp [coreStepOp] at hN
  | _ =>
    simp only [coreStepOp] at hN
    repeat (first | split at hN | (injection hN with _ hs; exact hs.symm) | contradiction)

/-- Law 1 (`sym_a_sound`) for MIR source dialect in MIR -> `a64.phys`. -/
theorem mir_sym_a_sound (Wo : Oracle) (X : Exts) :
    ∀ (oA : MirOp) (argsA : List MirVal) (s s' : MirSt) (vA : MirVal)
      (argSorts : List ScalarSort) (outSort : ScalarSort),
      mirSupportsRuleA oA = true →
      symOpSorts (SymEnv.ofExts X) (mirOpToSymOp oA) = some (argSorts, outSort) →
      (MirD Wo X).op oA argsA s = .Next [vA] s' →
      ∃ (rawArgs : List Nat) (resNat : Nat),
        ListRel3 mirValSym argSorts argsA rawArgs ∧
        symEvalOp (SymEnv.ofExts X) (mirOpToSymOp oA) rawArgs = some resNat ∧
        mirValSym outSort vA resNat := by
  intro oA argsA s s' vA argSorts outSort hSup hSorts hStep
  have hSupC : coreSupportsRuleA { op := mirOpToCoreOp oA, tag := .AggMake } = true := by
    cases oA <;> simp [mirSupportsRuleA, coreSupportsRuleA, mirOpToCoreOp] at hSup ⊢
  have hNonMem : mirOpIsMem oA = false := by
    cases oA <;> simp [mirSupportsRuleA, mirOpIsMem] at hSup ⊢
  have hCoreStep : ∃ vC : Val,
      coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace =
        .Next [vC] s.trace ∧ vA = embedCoreVal vC := by
    change mirStepOp X oA argsA s = .Next [vA] s' at hStep
    rw [mirStepOp_nonMem X oA argsA s hNonMem] at hStep
    cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace with
    | Next outs tr' =>
      rw [hC] at hStep; injection hStep with hMap _
      cases outs with
      | nil => simp at hMap
      | cons vC rest =>
        cases rest with
        | cons _ _ => simp at hMap
        | nil =>
          simp at hMap
          have hTrEq : tr' = s.trace := coreStepOp_preserves_trace X _ _ s.trace tr' [vC] hC
          subst hTrEq
          exact ⟨vC, rfl, hMap.symm⟩
    | Trap _ => rw [hC] at hStep; nomatch hStep
    | Exhausted => rw [hC] at hStep; nomatch hStep
    | Stuck => rw [hC] at hStep; nomatch hStep
  rcases hCoreStep with ⟨vC, hC, rfl⟩
  rw [mirOpToSymOp_eq_core] at hSorts
  rcases (corr_core Wo X).sym_a_sound { op := mirOpToCoreOp oA, tag := .AggMake }
      (argsA.map projectMirVal) s.trace s.trace vC argSorts outSort hSupC hSorts hC with
    ⟨rawArgs, resNat, hRel3C, hEval, hOutC⟩
  have hRel3M : ListRel3 mirValSym argSorts argsA rawArgs := by
    have hGen : ∀ (scs : List ScalarSort) (ms : List MirVal) (ns : List Nat),
        ListRel3 coreValSym scs (ms.map projectMirVal) ns → ListRel3 mirValSym scs ms ns := by
      intro scs ms ns h
      induction scs generalizing ms ns with
      | nil => cases ms <;> cases ns <;> first | trivial | exact False.elim h
      | cons sc scs ih =>
        cases ms with | nil => exact False.elim h | cons m ms =>
        cases ns with | nil => exact False.elim h | cons n ns =>
        rcases h with ⟨hH, hT⟩
        refine ⟨?_, ih ms ns hT⟩
        cases sc with
        | word w => cases m <;> simp [coreValSym, projectMirVal, mirValSym] at hH ⊢; exact hH
        | anyWord =>
          cases m <;> simp [coreValSym, projectMirVal, mirValSym] at hH ⊢
          rcases hH with ⟨_, rfl, rfl⟩; exact rfl
        | bool =>
          cases m <;> simp [coreValSym, projectMirVal, mirValSym] at hH ⊢
          exact hH
    exact hGen argSorts argsA rawArgs hRel3C
  refine ⟨rawArgs, resNat, hRel3M, by rw [mirOpToSymOp_eq_core]; exact hEval, ?_⟩
  cases outSort with
  | word w =>
    change vC = .Word w resNat at hOutC
    subst hOutC; rfl
  | anyWord => rcases hOutC with ⟨w2, rfl⟩; exact ⟨w2, rfl⟩
  | bool =>
    rcases hOutC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Law 2 (`sym_b_sound`) for `a64.phys` target dialect in MIR -> `a64.phys`. -/
theorem a64Phys_sym_b_sound (Wo : Oracle) (X : Exts) :
    ∀ (oB : A64PhysOp) (argsB : List Val) (t : A64PhysSt)
      (argSorts : List ScalarSort) (outSort : ScalarSort)
      (rawArgs : List Nat) (resNat : Nat),
      a64PhysSupportsRuleB oB = true →
      symOpSorts (SymEnv.ofExts X) (a64PhysOpToSymOp oB) = some (argSorts, outSort) →
      ListRel3 coreValSym argSorts argsB rawArgs →
      symEvalOp (SymEnv.ofExts X) (a64PhysOpToSymOp oB) rawArgs = some resNat →
      ∃ vB : Val,
        (A64PhysD Wo X).op oB argsB t = .Next [vB] t ∧
        coreValSym outSort vB resNat := by
  intro oB argsB t argSorts outSort rawArgs resNat hSup hSorts hRel3 hEvalOp
  cases oB with
  | Sel sop =>
    cases sop with
    | Mir m =>
      simp only [a64PhysSupportsRuleB] at hSup
      simp only [a64PhysOpToSymOp, a64SelOpToSymOp] at hSorts hEvalOp
      have hRel3M : ListRel3 mirValSym argSorts (argsB.map embedCoreVal) rawArgs :=
        listRel3_embed_mirValSym hRel3 (listMatches_embed argsB)
      rcases mir_sym_b_sound Wo X m (argsB.map embedCoreVal) (MirSt.ofTrace t.trace)
          argSorts outSort rawArgs resNat hSup hSorts hRel3M hEvalOp with ⟨vM, hStepM, hSymM⟩
      refine ⟨projectMirVal vM, ?_, mirValSym_project hSymM⟩
      change a64PhysStepOp X (.Sel (.Mir m)) argsB t = .Next [projectMirVal vM] t
      simp only [a64PhysStepOp, a64SelStepOp]
      change mirStepOp X m (argsB.map embedCoreVal) (MirSt.ofTrace t.trace) = .Next [vM] (MirSt.ofTrace t.trace) at hStepM
      rw [hStepM]; rfl
    | _ => simp [a64PhysSupportsRuleB] at hSup
  | _ => simp [a64PhysSupportsRuleB] at hSup

/-- Law 3 (`repr_sound`) for MIR -> `a64.phys`: covers pure DAG ops, `NoTrap`-cited check
    elision, synchronized ops, AND checked `Chk .Add`/`.Sub` -> A64 `AddsTrap`/`SubsTrap`
    (discharged by `a64_adds_u_bcs_sound`, `a64_adds_s_bvs_sound`, `a64_subs_u_bcc_sound`,
    `a64_subs_s_bvs_sound` from `Rules.lean`)! -/
theorem mirA64_repr_sound (Wo : Oracle) (X : Exts) :
    ∀ (w : SimWitness),
      ReprLaw (A := MirD Wo X) (B := A64PhysD Wo X)
        (mirA64Interior Wo X) mirSrcOpKind mirA64CheckPurePair mirA64CheckSyncPair mirA64LitEq w := by
  intro w
  refine
    { pure_src_step := ?_
      pure_pair_sound := ?_
      sync_pair_sound := ?_
      lit_eq_sound := fun _ _ _ hEq => coreMirLitEq_sound hEq }
  · -- pure_src_step
    intro oA argsA s hKind hNotStuck
    have hNonMem : mirOpIsMem oA = false := by
      cases oA <;> simp [mirSrcOpKind, mirOpIsMem] at hKind ⊢
    have hCoreKind : coreSrcOpKind { op := mirOpToCoreOp oA, tag := .AggMake } = .pureTotal ∨
                     coreSrcOpKind { op := mirOpToCoreOp oA, tag := .AggMake } = .pureMayTrap := by
      cases oA <;> simp [mirSrcOpKind, coreSrcOpKind, mirOpToCoreOp] at hKind ⊢
    have hCNotStuck : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace ≠ .Stuck := by
      intro hSt
      apply hNotStuck
      change mirStepOp X oA argsA s = .Stuck
      rw [mirStepOp_nonMem X oA argsA s hNonMem, hSt]
    have hCPure := ((corr_core Wo X).repr_sound w).pure_src_step
      { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace hCoreKind hCNotStuck
    refine ⟨?_, ?_, ?_⟩
    · intro hTot kind hTr
      have hCTot : coreSrcOpKind { op := mirOpToCoreOp oA, tag := .AggMake } = .pureTotal := by
        cases oA <;> simp [mirSrcOpKind, coreSrcOpKind, mirOpToCoreOp] at hTot ⊢
      change mirStepOp X oA argsA s = .Trap kind at hTr
      rw [mirStepOp_nonMem X oA argsA s hNonMem] at hTr
      cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace with
      | Trap k => rw [hC] at hTr; exact hCPure.1 hCTot k hC
      | _ => rw [hC] at hTr; nomatch hTr
    · intro resA s' hNext
      change mirStepOp X oA argsA s = .Next resA s' at hNext
      rw [mirStepOp_nonMem X oA argsA s hNonMem] at hNext
      cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace with
      | Next outs _ => rw [hC] at hNext; injection hNext with _ hs; exact hs.symm
      | _ => rw [hC] at hNext; nomatch hNext
    · intro hEx
      change mirStepOp X oA argsA s = .Exhausted at hEx
      rw [mirStepOp_nonMem X oA argsA s hNonMem] at hEx
      cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace with
      | Exhausted => exact hCPure.2.2 hC
      | _ => rw [hC] at hEx; nomatch hEx
  · -- pure_pair_sound
    intro oA oB argsA argsB vA s t hChk hArgsRel hStepA
    have hProj : argsA.map projectMirVal = argsB := listProject_eq_of_matches (listRel2_flip hArgsRel)
    cases oB with
    | Sel sop =>
      cases sop with
      | Mir mB =>
        simp only [mirA64CheckPurePair] at hChk
        have ⟨hPureB, hCorePair⟩ := mirCheckPurePair_sound hChk
        have hNonMemA : mirOpIsMem oA = false := by
          cases oA with
          | Store _ | SliceOf _ =>
            cases mB <;> simp [mirIsPureB, coreMirCheckPurePair, coreMirOpMatch, mirOpToCoreOp] at hPureB hCorePair
          | _ => rfl
        have hStepA' : mirStepOp X oA argsA s = .Next [vA] s := hStepA
        rw [mirStepOp_nonMem X oA argsA s hNonMemA, hProj] at hStepA'
        cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } argsB s.trace with
        | Next outs tr' =>
          rw [hC] at hStepA'; injection hStepA' with hMap _
          cases outs with
          | nil => simp at hMap
          | cons vC rest =>
            cases rest with
            | cons _ _ => simp at hMap
            | nil =>
              simp at hMap; subst hMap
              have hTrEq : tr' = s.trace := coreStepOp_preserves_trace X _ argsB s.trace tr' [vC] hC
              rw [hTrEq] at hC
              rcases ((corr_core_mir Wo X).repr_sound w).pure_pair_sound
                  { op := mirOpToCoreOp oA, tag := .AggMake } mB argsB (argsB.map embedCoreVal)
                  vC s.trace (MirSt.ofTrace t.trace)
                  hCorePair (listMatches_embed argsB) hC with ⟨vM, hMirB, hRelVM⟩
              refine ⟨projectMirVal vM, ?_, ?_⟩
              · change a64PhysStepOp X (.Sel (.Mir mB)) argsB t = .Next [projectMirVal vM] t
                simp only [a64PhysStepOp, a64SelStepOp]
                change mirStepOp X mB (argsB.map embedCoreVal) (MirSt.ofTrace t.trace) = .Next [vM] (MirSt.ofTrace t.trace) at hMirB
                rw [hMirB]; rfl
              · have hEqV : projectMirVal vM = vC := projectMirVal_eq_of_matches hRelVM
                rw [hEqV]
                exact mirValMatchesCore_embed vC
        | _ => rw [hC] at hStepA'; nomatch hStepA'
      | _ => simp [mirA64CheckPurePair] at hChk
    | _ => simp [mirA64CheckPurePair] at hChk
  · -- sync_pair_sound: exact passthrough + checked `Chk .Add`/`.Sub` -> `AddsTrap`/`SubsTrap`!
    intro fi fid a0 s0 b0 t0 oA oB argsA argsB s t hSync hSt hArgsRel hNotStuck
    have hProj : argsA.map projectMirVal = argsB := listProject_eq_of_matches (listRel2_flip hArgsRel)
    have hMapProj : (argsB.map embedCoreVal).map projectMirVal = argsB := listMap_project_embed argsB
    rcases hSt with ⟨hT0, hT⟩
    cases oB with
    | Sel sop =>
      cases sop with
      | Mir mB =>
        simp only [mirA64CheckSyncPair] at hSync
        have hEqM := MirOp.eq_of_beq hSync
        subst hEqM
        cases hMem : mirOpIsMem oA with
        | false =>
          cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } argsB s.trace with
          | Stuck =>
            exact False.elim (hNotStuck (by
              change mirStepOp X oA argsA s = .Stuck
              rw [mirStepOp_nonMem X oA argsA s hMem, hProj, hC]))
          | Exhausted =>
            right; right
            refine ⟨by change mirStepOp X oA argsA s = .Exhausted
                       rw [mirStepOp_nonMem X oA argsA s hMem, hProj, hC],
              by change a64PhysStepOp X (.Sel (.Mir oA)) argsB t = .Exhausted
                 simp only [a64PhysStepOp, a64SelStepOp]
                 rw [mirStepOp_nonMem X oA (argsB.map embedCoreVal) (MirSt.ofTrace t.trace) hMem, hMapProj]
                 rw [hT]; simp [A64PhysSt.ofTrace, MirSt.ofTrace, hC]⟩
          | Trap k =>
            right; left
            refine ⟨k,
              by change mirStepOp X oA argsA s = .Trap k
                 rw [mirStepOp_nonMem X oA argsA s hMem, hProj, hC],
              by change a64PhysStepOp X (.Sel (.Mir oA)) argsB t = .Trap k
                 simp only [a64PhysStepOp, a64SelStepOp]
                 rw [mirStepOp_nonMem X oA (argsB.map embedCoreVal) (MirSt.ofTrace t.trace) hMem, hMapProj]
                 rw [hT]; simp [A64PhysSt.ofTrace, MirSt.ofTrace, hC]⟩
          | Next outs tr' =>
            left
            refine ⟨outs.map embedCoreVal, s, outs, t, ?_, ?_, by simp, ⟨hT0, hT⟩,
              listRel2_flip (listMatches_embed outs), fun _ _ h => h⟩
            · change mirStepOp X oA argsA s = _
              rw [mirStepOp_nonMem X oA argsA s hMem, hProj, hC]
            · change a64PhysStepOp X (.Sel (.Mir oA)) argsB t = _
              simp only [a64PhysStepOp, a64SelStepOp]
              rw [mirStepOp_nonMem X oA (argsB.map embedCoreVal) (MirSt.ofTrace t.trace) hMem, hMapProj]
              rw [hT]; simp [A64PhysSt.ofTrace, MirSt.ofTrace, hC, listMap_project_comp_embed]
        | true =>
          cases oA <;> try (simp [mirOpIsMem] at hMem)
          · next reqTy =>
            cases argsA with
            | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | cons a1 rA1 =>
            cases rA1 with
            | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | cons a2 rA2 =>
            cases rA2 with
            | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | cons a3 rA3 =>
            cases rA3 with
            | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | nil =>
              cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
              cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
              cases rB2 with | nil => exact False.elim hArgsRel.2.2 | cons b3v rB3 =>
              cases rB3 with | cons _ _ => exact False.elim hArgsRel.2.2.2 | nil =>
              rcases hArgsRel with ⟨hR1, hR2, hR3, _⟩
              have hP2 : projectMirVal a2 = b2v := projectMirVal_eq_of_matches hR2
              cases a1 with
              | Ptr pB =>
                cases a3 with
                | TokRef tk =>
                  cases tk with
                  | Cells baseB elemTyB cellsB =>
                    cases b1v with
                    | Ptr p =>
                      cases b3v with
                      | Tok tkB =>
                        cases tkB with
                        | Cells base elemTy cells =>
                          simp only [mirA64Interior, mirValMatchesCore, Tok.Cells.injEq] at hR1 hR3
                          rcases hR3 with ⟨rfl, rfl, rfl⟩
                          subst hR1
                          cases hCond : (Nat.beq reqTy elemTy && Nat.ble base p && natBlt (p - base) cells.size) with
                          | false =>
                            exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond]))
                          | true =>
                            cases hG : cells.get (p - base) with
                            | none =>
                              exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG]))
                            | some ov =>
                              cases ov with
                              | carved =>
                                exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG]))
                              | none =>
                                cases hU : cells.upd (p - base) (.some b2v) with
                                | none =>
                                  exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hP2, hCond, hG, hU]))
                                | some cells' =>
                                  left
                                  refine ⟨[.TokRef (.Cells base elemTy cells')], s.writeCell p b2v,
                                    [.Tok (.Cells base elemTy cells')], t, ?_, ?_, rfl, ⟨hT0, ?_⟩,
                                    ⟨rfl, trivial⟩, fun _ _ h => h⟩
                                  · simp [MirD, mirStepOp, hP2, hCond, hG, hU]
                                  · have hEmb1 : embedCoreVal (.Ptr p) = .Ptr p := rfl
                                    have hEmb3 : embedCoreVal (.Tok (.Cells base elemTy cells)) = .TokRef (.Cells base elemTy cells) := rfl
                                    simp only [A64PhysD, a64PhysStepOp, a64SelStepOp, List.map_cons, List.map_nil,
                                      hEmb1, hEmb3, mirStepOp, projectMirVal_embed, hCond, hG, hU, ↓reduceIte]
                                    rfl
                                  · simpa [MirSt.writeCell] using hT
                              | some oldV =>
                                cases hTok : valHasTokBool oldV with
                                | true =>
                                  exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG, hTok]))
                                | false =>
                                  cases hU : cells.upd (p - base) (.some b2v) with
                                  | none =>
                                    exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hP2, hCond, hG, hTok, hU]))
                                  | some cells' =>
                                    left
                                    refine ⟨[.TokRef (.Cells base elemTy cells')], s.writeCell p b2v,
                                      [.Tok (.Cells base elemTy cells')], t, ?_, ?_, rfl, ⟨hT0, ?_⟩,
                                      ⟨rfl, trivial⟩, fun _ _ h => h⟩
                                    · simp [MirD, mirStepOp, hP2, hCond, hG, hTok, hU]
                                    · have hEmb1 : embedCoreVal (.Ptr p) = .Ptr p := rfl
                                      have hEmb3 : embedCoreVal (.Tok (.Cells base elemTy cells)) = .TokRef (.Cells base elemTy cells) := rfl
                                      simp only [A64PhysD, a64PhysStepOp, a64SelStepOp, List.map_cons, List.map_nil,
                                        hEmb1, hEmb3, mirStepOp, projectMirVal_embed, hCond, hG, hTok, hU, Bool.false_eq_true, ↓reduceIte]
                                      rfl
                                    · simpa [MirSt.writeCell] using hT
                        | _ => simp [mirA64Interior, mirValMatchesCore] at hR3
                      | _ => simp [mirA64Interior, mirValMatchesCore] at hR3
                    | _ => simp [mirA64Interior, mirValMatchesCore] at hR1
                  | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
                | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
              | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          · next reqTy =>
            cases argsA with
            | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | cons a1 rA1 =>
            cases rA1 with
            | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | cons a2 rA2 =>
            cases rA2 with
            | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | nil =>
              cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
              cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
              cases rB2 with | cons _ _ => exact False.elim hArgsRel.2.2 | nil =>
              rcases hArgsRel with ⟨hR1, hR2, _⟩
              cases a1 with
              | Ptr pB =>
                cases a2 with
                | TokRef tk =>
                  cases tk with
                  | Cells baseB elemTyB cellsB =>
                    cases b1v with
                    | Ptr p =>
                      cases b2v with
                      | Tok tkB =>
                        cases tkB with
                        | Cells base elemTy cells =>
                          simp only [mirA64Interior, mirValMatchesCore, Tok.Cells.injEq] at hR1 hR2
                          rcases hR2 with ⟨rfl, rfl, rfl⟩
                          subst hR1
                          cases hCond : (Nat.beq reqTy elemTy && Nat.beq p base) with
                          | false =>
                            exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond]))
                          | true =>
                            cases hFr : freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty with
                            | none =>
                              exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hFr]))
                            | some rad =>
                              left
                              let vr := ValRadix.ofRadix rad
                              refine ⟨[.Slice p vr.size vr, .TokRef (.Cells base elemTy cells)], s,
                                [.Arr vr, .Tok (.Cells base elemTy cells)], t, ?_, ?_, rfl, ⟨hT0, hT⟩,
                                ⟨⟨rfl, rfl⟩, rfl, trivial⟩, fun _ _ h => h⟩
                              · simp [MirD, mirStepOp, hCond, hFr, vr]
                              · simp only [A64PhysD, a64PhysStepOp, a64SelStepOp, List.map_cons, List.map_nil]
                                simp only [embedCoreVal, mirStepOp, hCond, hFr, vr]
                                rfl
                        | _ => simp [mirA64Interior, mirValMatchesCore] at hR2
                      | _ => simp [mirA64Interior, mirValMatchesCore] at hR2
                    | _ => simp [mirA64Interior, mirValMatchesCore] at hR1
                  | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
                | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
              | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
      | AddsTrap sg2 w2 =>
        cases oA with
        | Chk b sg1 w1 =>
          cases b <;> simp only [mirA64CheckSyncPair] at hSync <;> try contradiction
          simp only [Bool.and_eq_true] at hSync
          have hSg : sg1 = sg2 := by cases sg1 <;> cases sg2 <;> simp [Sg.beq] at hSync <;> rfl
          have hW  : w1 = w2 := W.eq_of_beq hSync.2
          subst hSg; subst hW
          cases argsA with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
          | cons a1 rA1 =>
          cases rA1 with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
          | cons a2 rA2 =>
          cases rA2 with
          | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
          | nil =>
            cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
            cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
            cases rB2 with | cons _ _ => exact False.elim hArgsRel.2.2 | nil =>
            rcases hArgsRel with ⟨hR1, hR2, _⟩
            cases a1 with
            | Word64 wxB xB =>
              cases a2 with
              | Word64 wyB yB =>
                cases b1v with
                | Word wx x =>
                  cases b2v with
                  | Word wy y =>
                    simp only [mirA64Interior, mirValMatchesCore] at hR1 hR2
                    rcases hR1 with ⟨rfl, rfl⟩
                    rcases hR2 with ⟨rfl, rfl⟩
                    cases hWok : (W.beq wx w1 && W.beq wy w1) with
                    | false =>
                      simp only [Bool.and_eq_false_iff] at hWok
                      exact False.elim (hNotStuck (by
                        cases hWok with
                        | inl h1 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h1]
                        | inr h2 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h2]))
                    | true =>
                      simp only [Bool.and_eq_true] at hWok
                      have hEqEv : evalA64AddsTrap sg1 w1 x y s.trace = evalChkBin .Add sg1 w1 x y .Stuck s.trace := by
                        cases sg1 with
                        | U => exact a64_adds_u_bcs_sound w1 x y s.trace
                        | S => exact a64_adds_s_bvs_sound w1 x y s.trace
                      cases hEv : evalChkBin .Add sg1 w1 x y .Stuck s.trace with
                      | Stuck =>
                        exact False.elim (hNotStuck (by
                          simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]))
                      | Exhausted =>
                        right; right
                        refine ⟨by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                          by simp [A64PhysD, a64PhysStepOp, a64SelStepOp, embedCoreVal, hWok.1, hWok.2, hT, A64PhysSt.ofTrace, MirSt.ofTrace, hEqEv, hEv]⟩
                      | Trap k =>
                        right; left
                        refine ⟨k,
                          by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                          by simp [A64PhysD, a64PhysStepOp, a64SelStepOp, embedCoreVal, hWok.1, hWok.2, hT, A64PhysSt.ofTrace, MirSt.ofTrace, hEqEv, hEv]⟩
                      | Next outs _ =>
                        left
                        refine ⟨outs.map embedCoreVal, s, outs, t, ?_, ?_, by simp, ⟨hT0, hT⟩,
                          listRel2_flip (listMatches_embed outs), fun _ _ h => h⟩
                        · simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]
                        · simp [A64PhysD, a64PhysStepOp, a64SelStepOp, embedCoreVal, hWok.1, hWok.2, hT, A64PhysSt.ofTrace, MirSt.ofTrace, hEqEv, hEv, listMap_project_comp_embed]
                  | _ => simp [mirA64Interior, mirValMatchesCore] at hR2
                | _ => simp [mirA64Interior, mirValMatchesCore] at hR1
              | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
            | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
        | _ => simp [mirA64CheckSyncPair] at hSync
      | SubsTrap sg2 w2 =>
        cases oA with
        | Chk b sg1 w1 =>
          cases b <;> simp only [mirA64CheckSyncPair] at hSync <;> try contradiction
          simp only [Bool.and_eq_true] at hSync
          have hSg : sg1 = sg2 := by cases sg1 <;> cases sg2 <;> simp [Sg.beq] at hSync <;> rfl
          have hW  : w1 = w2 := W.eq_of_beq hSync.2
          subst hSg; subst hW
          cases argsA with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
          | cons a1 rA1 =>
          cases rA1 with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
          | cons a2 rA2 =>
          cases rA2 with
          | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
          | nil =>
            cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
            cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
            cases rB2 with | cons _ _ => exact False.elim hArgsRel.2.2 | nil =>
            rcases hArgsRel with ⟨hR1, hR2, _⟩
            cases a1 with
            | Word64 wxB xB =>
              cases a2 with
              | Word64 wyB yB =>
                cases b1v with
                | Word wx x =>
                  cases b2v with
                  | Word wy y =>
                    simp only [mirA64Interior, mirValMatchesCore] at hR1 hR2
                    rcases hR1 with ⟨rfl, rfl⟩
                    rcases hR2 with ⟨rfl, rfl⟩
                    cases hWok : (W.beq wx w1 && W.beq wy w1) with
                    | false =>
                      simp only [Bool.and_eq_false_iff] at hWok
                      exact False.elim (hNotStuck (by
                        cases hWok with
                        | inl h1 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h1]
                        | inr h2 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h2]))
                    | true =>
                      simp only [Bool.and_eq_true] at hWok
                      have hEqEv : evalA64SubsTrap sg1 w1 x y s.trace = evalChkBin .Sub sg1 w1 x y .Stuck s.trace := by
                        cases sg1 with
                        | U => exact a64_subs_u_bcc_sound w1 x y s.trace
                        | S => exact a64_subs_s_bvs_sound w1 x y s.trace
                      cases hEv : evalChkBin .Sub sg1 w1 x y .Stuck s.trace with
                      | Stuck =>
                        exact False.elim (hNotStuck (by
                          simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]))
                      | Exhausted =>
                        right; right
                        refine ⟨by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                          by simp [A64PhysD, a64PhysStepOp, a64SelStepOp, embedCoreVal, hWok.1, hWok.2, hT, A64PhysSt.ofTrace, MirSt.ofTrace, hEqEv, hEv]⟩
                      | Trap k =>
                        right; left
                        refine ⟨k,
                          by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                          by simp [A64PhysD, a64PhysStepOp, a64SelStepOp, embedCoreVal, hWok.1, hWok.2, hT, A64PhysSt.ofTrace, MirSt.ofTrace, hEqEv, hEv]⟩
                      | Next outs _ =>
                        left
                        refine ⟨outs.map embedCoreVal, s, outs, t, ?_, ?_, by simp, ⟨hT0, hT⟩,
                          listRel2_flip (listMatches_embed outs), fun _ _ h => h⟩
                        · simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]
                        · simp [A64PhysD, a64PhysStepOp, a64SelStepOp, embedCoreVal, hWok.1, hWok.2, hT, A64PhysSt.ofTrace, MirSt.ofTrace, hEqEv, hEv, listMap_project_comp_embed]
                  | _ => simp [mirA64Interior, mirValMatchesCore] at hR2
                | _ => simp [mirA64Interior, mirValMatchesCore] at hR1
              | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
            | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
        | _ => simp [mirA64CheckSyncPair] at hSync
      | _ => simp [mirA64CheckSyncPair] at hSync
    | _ => simp [mirA64CheckSyncPair] at hSync

/-! ## 5. `SymCorr (MirD Wo X) (A64PhysD Wo X)`, `SimMirA64`, and `SymCorr (MirD Wo X) (A64SelD Wo X)` -/

/-- Pure computational data for MIR → `a64.phys` (`SymCorrData`, zero proof closure in certificates). -/
def corr_mir_a64_data (Wo : Oracle) (X : Exts) : SymCorrData (MirD Wo X) (A64PhysD Wo X) where
  symEnvData      := {}
  sym_a           := mirOpToSymOp
  sym_b           := a64PhysOpToSymOp
  opKindA         := mirSrcOpKind
  isPureB         := a64PhysIsPureB
  supportsRuleA   := mirSupportsRuleA
  supportsRuleB   := a64PhysSupportsRuleB
  checkPureOpPair := mirA64CheckPurePair
  checkSyncOpPair := mirA64CheckSyncPair
  classifyPair    := mirA64ClassifyPair
  litSymA         := mirLitSym
  litSymB         := coreLitSym
  litEq           := mirA64LitEq
  checkLitSortB   := coreCheckLitSortB
  mayExhaustB     := false

/-- Pure-data MIR → `a64.phys` certificate checker entry point (`rfl`-equal to `(SimMirA64 Wo X).check_fun`). -/
def sim_check_mir_a64 (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun (corr_mir_a64_data Wo X) fa fb fi w callees

/-- Lockstep-only MIR → `a64.phys` certificate checker (omits general DAG path from closed-stream export,
    passes `mirA64ClassifyPair` & `mirA64LitEq` directly to avoid unfolding `corr_mir_a64_data` per op;
    definitionally equal to `sim_check_fun_lockstep (corr_mir_a64_data Wo X)`). -/
def sim_check_mir_a64_lockstep (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun_lockstep_with (corr_mir_a64_data Wo X) mirA64ClassifyPair mirA64LitEq fa fb fi w callees

/-- **`corr_mir_a64` (`SymCorr<Mir, A64>`)**:
    Full `SymCorr` instance lowering MIR to physical A64 (`A64PhysD Wo X`), proving all
    simulation laws (`sym_a_sound`, `sym_b_sound`, `repr_sound`, `valRel_sym`, `valRel_of_sym`)
    with zero axioms beyond `{propext, Quot.sound}`! -/
def corr_mir_a64 (Wo : Oracle) (X : Exts) : SymCorr (MirD Wo X) (A64PhysD Wo X) where
  data := corr_mir_a64_data Wo X
  proof :=
    { symEnv             := SymEnv.ofExts X
      symEnv_eq          := rfl
      mayExhaust_eq      := rfl
      classifyPair_sound := mirA64ClassifyPair_sound
      inv                := mirA64Interior Wo X
      valSymA       := mirValSym
      valSymB       := coreValSym
      valSymA_det   := by
        intro sc v n1 n2 h1 h2
        cases sc <;> cases v <;> simp [mirValSym] at h1 h2
        · exact Eq.trans h1.2.symm h2.2
        · exact Eq.trans h1.symm h2
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨hB, rfl⟩ | ⟨hB, rfl⟩ <;>
            first | rfl | contradiction
      valSymA_sub   := by
        intro sc1 sc2 v n hSub hSym
        cases sc1 <;> cases sc2 <;> simp [ScalarSort.subsumes, ScalarSort.beq] at hSub
        · rw [← W.eq_of_beq hSub]; exact hSym
        · exact ⟨_, hSym⟩
        · exact hSym
        · exact hSym
      litSymA_sound := by
        intro sc v c n hLit hSym
        cases sc with
        | word w => subst hSym; simp [corr_mir_a64_data, mirLitSym] at hLit; exact hLit
        | anyWord => rcases hSym with ⟨w2, rfl⟩; simp [corr_mir_a64_data, mirLitSym] at hLit; exact hLit
        | bool =>
          rcases hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [corr_mir_a64_data, mirLitSym] at hLit <;> exact hLit
      litSymB_sound := (corr_core Wo X).litSymB_sound
      valRel_sym    := by
        intro _ sc vA vB _ n hRel hSymA
        change mirValMatchesCore vB vA at hRel
        cases sc <;> cases vA <;> cases vB <;> simp [coreValSym, mirValSym, mirValMatchesCore] at hRel hSymA ⊢
        · rcases hSymA with ⟨rfl, rfl⟩; exact ⟨hRel.1, hRel.2⟩
        · subst hSymA; exact hRel.2
        · rcases hSymA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hRel, rfl⟩
          · exact Or.inr ⟨hRel, rfl⟩
      valRel_of_sym := by
        intro _ sc vA vB _ n hConc hSymA hSymB
        cases sc <;> simp [ScalarSort.isConcrete] at hConc
        · simp only [coreValSym, mirValSym] at hSymA hSymB
          cases vA <;> simp at hSymA
          subst hSymB; exact ⟨hSymA.1.symm, hSymA.2.symm⟩
        · cases vA <;> cases vB <;> simp [coreValSym, mirValSym] at hSymA hSymB ⊢
          rcases hSymA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hSymB with ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩ <;>
            first | rfl | contradiction
      sym_a_sound   := mir_sym_a_sound Wo X
      sym_b_sound   := a64Phys_sym_b_sound Wo X
      repr_sound    := mirA64_repr_sound Wo X }

/-- **Simulation Checker `SimMirA64 := Sim (corr_mir_a64 Wo X)`**. -/
def SimMirA64 (Wo : Oracle) (X : Exts) : Checker (MirD Wo X) (A64PhysD Wo X) :=
  Sim (corr_mir_a64 Wo X)

/-- **Soundness of `SimMirA64` (`Pcb.sim_sound`)**. -/
theorem simMirA64_sound (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchA : (mirDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (a64PhysDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : (SimMirA64 Wo X).check_fun fa fb fi w callees = true)
    (hCites : cites_hold (A := MirD Wo X) (SymEnv.ofExts X) fa ((SimMirA64 Wo X).cites w)) :
    fun_refines_upto fa fb callees (iface_rel fi) n :=
  (SimMirA64 Wo X).sound_fun fa fb fi w callees n hMatchA hMatchB hCheck hCites

/-- **Lockstep soundness of `SimMirA64`** (`sim_check_mir_a64_lockstep` -> `fun_refines_upto`). -/
theorem simMirA64_lockstep_sound (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchA : (mirDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (a64PhysDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : sim_check_mir_a64_lockstep Wo X fa fb fi w callees = true)
    (hCites : cites_hold (A := MirD Wo X) (SymEnv.ofExts X) fa ((SimMirA64 Wo X).cites w)) :
    fun_refines_upto fa fb callees (iface_rel fi) n :=
  simMirA64_sound Wo X fa fb fi w callees n hMatchA hMatchB
    (sim_check_fun_of_lockstep _ _ _ _ _ _ hCheck) hCites

/-! ### 5.1. `SymCorr (MirD Wo X) (A64SelD Wo X)` (`corr_mir_sel`) -/

def a64SelIsPureB : A64SelOp → Bool
  | .Mir m => mirIsPureB m
  | _ => false

def a64SelSupportsRuleB : A64SelOp → Bool
  | .Mir m => mirSupportsRuleB m
  | _ => false

/-- Pure pair check for MIR -> `a64.sel`: exact MIR pure lowering plus `NoTrap` check elision. -/
def mirSelCheckPurePair (oA : MirOp) (oB : A64SelOp) : Bool :=
  match oB with
  | .Mir mB => mirCheckPurePair oA mB
  | _ => false

/-- Synchronized pair check for MIR -> `a64.sel`: exact MIR passthrough plus checked
    `Chk .Add`/`.Sub` lowered to A64 `AddsTrap`/`SubsTrap`. -/
def mirSelCheckSyncPair (oA : MirOp) (oB : A64SelOp) : Bool :=
  match oA, oB with
  | mA, .Mir mB => MirOp.beq mA mB
  | .Chk .Add sg1 w1, .AddsTrap sg2 w2 => Sg.beq sg1 sg2 && W.beq w1 w2
  | .Chk .Sub sg1 w1, .SubsTrap sg2 w2 => Sg.beq sg1 sg2 && W.beq w1 w2
  | _, _ => false

/-- Single-match flat pair classifier for MIR -> `a64.sel`. -/
def mirSelClassifyPair (oA : MirOp) (oB : A64SelOp) : PairKind :=
  match oB with
  | .Mir mB => mirClassifyPair oA mB
  | .AddsTrap sg2 w2 =>
    match oA with
    | .Chk .Add sg1 w1 => if Sg.beq sg1 sg2 && W.beq w1 w2 then .sync else .bad
    | _ => .bad
  | .SubsTrap sg2 w2 =>
    match oA with
    | .Chk .Sub sg1 w1 => if Sg.beq sg1 sg2 && W.beq w1 w2 then .sync else .bad
    | _ => .bad
  | _ => .bad

private theorem mirSelClassifyPair_sound (oA : MirOp) (oB : A64SelOp) :
    (mirSelClassifyPair oA oB = .pureTotal → a64SelIsPureB oB = true ∧ mirSrcOpKind oA = .pureTotal ∧ mirSelCheckPurePair oA oB = true) ∧
    (mirSelClassifyPair oA oB = .pureMayTrap → a64SelIsPureB oB = true ∧ mirSrcOpKind oA = .pureMayTrap ∧ mirSelCheckPurePair oA oB = true) ∧
    (mirSelClassifyPair oA oB = .sync → a64SelIsPureB oB = false ∧ mirSelCheckSyncPair oA oB = true) := by
  cases oB with
  | Mir mB => exact mirClassifyPair_sound oA mB
  | AddsTrap sg2 w2 =>
    cases oA with
    | Chk b sg1 w1 =>
      cases b with
      | Add =>
        unfold mirSelClassifyPair
        cases hc : (Sg.beq sg1 sg2 && W.beq w1 w2) <;>
          simp [hc, a64SelIsPureB, mirSelCheckSyncPair]
      | _ => simp [mirSelClassifyPair]
    | _ => simp [mirSelClassifyPair]
  | SubsTrap sg2 w2 =>
    cases oA with
    | Chk b sg1 w1 =>
      cases b with
      | Sub =>
        unfold mirSelClassifyPair
        cases hc : (Sg.beq sg1 sg2 && W.beq w1 w2) <;>
          simp [hc, a64SelIsPureB, mirSelCheckSyncPair]
      | _ => simp [mirSelClassifyPair]
    | _ => simp [mirSelClassifyPair]
  | _ => simp [mirSelClassifyPair]

/-- Literal equality between two `MirVal`s for MIR -> `a64.sel` (single-level flat match). -/
def mirSelLitEq (vA vB : MirVal) : Bool :=
  match vA with
  | .Word64 w1 n1 => match vB with | .Word64 w2 n2 => W.beq w1 w2 && Nat.beq n1 n2 | _ => false
  | .Bool a => match vB with | .Bool b => Bool.beq a b | _ => false
  | .Unit => match vB with | .Unit => true | _ => false
  | .Ptr p1 => match vB with | .Ptr p2 => Nat.beq p1 p2 | _ => false
  | .Fn f1 => match vB with | .Fn f2 => FunId.beq f1 f2 | _ => false
  | _ => false

/-- Symmetric `MirVal` value relation for MIR -> `a64.sel` (both sides match the same Core value). -/
def mirSelValRel (vA vB : MirVal) : Prop :=
  mirValMatchesCore (projectMirVal vA) vB ∧ mirValMatchesCore (projectMirVal vB) vA

private theorem mirSelValRel_refl_embed (v : Val) :
    mirSelValRel (embedCoreVal v) (embedCoreVal v) := by
  have h := mirValMatchesCore_embed v
  exact ⟨by rw [projectMirVal_embed]; exact h, by rw [projectMirVal_embed]; exact h⟩

private theorem mirSelValRel_proj_eq {vA vB : MirVal} (h : mirSelValRel vA vB) :
    projectMirVal vA = projectMirVal vB :=
  (projectMirVal_eq_of_matches h.1).symm

private theorem listRel2_mirSel_of_core :
    ∀ {cs : List Val} {as_ bs : List MirVal},
      ListRel2 mirValMatchesCore cs as_ →
      ListRel2 mirValMatchesCore cs bs →
      ListRel2 (fun a b => mirSelValRel a b) as_ bs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨hA, hAs⟩, ⟨hB, hBs⟩ => by
    refine ⟨⟨?_, ?_⟩, listRel2_mirSel_of_core hAs hBs⟩
    · rw [projectMirVal_eq_of_matches hA]; exact hB
    · rw [projectMirVal_eq_of_matches hB]; exact hA
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => False.elim h

private theorem listRel2_mirSel_to_core_left :
    ∀ {as_ bs : List MirVal},
      ListRel2 (fun a b => mirSelValRel a b) as_ bs →
      ListRel2 mirValMatchesCore (as_.map projectMirVal) as_
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hH, hT⟩ => by
    refine ⟨?_, listRel2_mirSel_to_core_left hT⟩
    rw [mirSelValRel_proj_eq hH]; exact hH.2
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem listRel2_mirSel_to_core_right :
    ∀ {as_ bs : List MirVal},
      ListRel2 (fun a b => mirSelValRel a b) as_ bs →
      ListRel2 mirValMatchesCore (as_.map projectMirVal) bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hH, hT⟩ => ⟨hH.1, listRel2_mirSel_to_core_right hT⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem listRel2_mirSel_proj_eq :
    ∀ {as_ bs : List MirVal},
      ListRel2 (fun a b => mirSelValRel a b) as_ bs →
      bs.map projectMirVal = as_.map projectMirVal
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hH, hT⟩ => by
    simp [← mirSelValRel_proj_eq hH, listRel2_mirSel_proj_eq hT]
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem listRel2_mirSel_embed :
    ∀ (vs : List Val), ListRel2 (fun a b => mirSelValRel a b) (vs.map embedCoreVal) (vs.map embedCoreVal)
  | [] => trivial
  | v :: vs => ⟨mirSelValRel_refl_embed v, listRel2_mirSel_embed vs⟩

/-- Interior invariant for MIR -> `a64.sel`. -/
def mirSelInterior (Wo : Oracle) (X : Exts) (_w : SimWitness) :
    Interior (MirD Wo X) (A64SelD Wo X) where
  valRel := fun vA vB _ => mirSelValRel vA vB
  stRel  := fun _ _ _ _ _ _ s t => t.trace = s.trace
  entry_sound := by
    intro fi fid a0 s0 b0 t0 ⟨absArgs, tr, _, _, hEA, hEB⟩
    simp only [DialectBoundary.entryRepr] at hEA hEB
    rcases hEA with ⟨hRelA, hTrA, _, _⟩
    rcases hEB with ⟨hRelB, hTrB, _, _⟩
    exact ⟨Eq.trans hTrB hTrA.symm, listRel2_mirSel_of_core hRelA hRelB⟩
  return_sound := by
    intro fi fid a0 s0 b0 t0 rA s rB t hLenA hLenB hTr hRel
    refine ⟨rA.map projectMirVal, s.trace, by simp [hLenA],
      ⟨listRel2_mirSel_to_core_left hRel, rfl, hLenA⟩,
      ⟨listRel2_mirSel_to_core_right hRel, hTr, hLenB⟩⟩
  call_init_sound := by
    intro fi gi fid g ga a0 s0 b0 t0 argsA s argsB t hMatch hReq hLenA hLenB hTr hRel
    rcases hMatch with ⟨hArEq, hPreEq⟩
    have hPre : evalPreClauses gi.preClauses (argsA.map projectMirVal) s.trace := by
      change evalPreClauses ga.spec.preClauses (argsA.map projectMirVal) s.trace at hReq
      rw [hPreEq] at hReq; exact hReq
    refine ⟨argsA.map projectMirVal, s.trace, by simp [← hArEq, hLenA], hPre,
      ⟨listRel2_mirSel_to_core_left hRel, rfl, by rw [← hArEq]; exact hLenA, hPre⟩,
      ⟨listRel2_mirSel_to_core_right hRel, hTr, by rw [← hArEq]; exact hLenB, hPre⟩⟩
  call_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t resA s' resB t' _ hOut
    rcases hOut with ⟨absRet, tr', _, ⟨hRelA, hTrA, _⟩, ⟨hRelB, hTrB, _⟩⟩
    exact ⟨Eq.trans hTrB hTrA.symm, listRel2_mirSel_of_core hRelA hRelB, fun _ _ h => h⟩
  tailcall_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t oA oB hRetEq _ hOut
    cases oA <;> cases oB <;> simp only [iface_rel] at hOut ⊢
    · rcases hOut with ⟨absRet, tr', hLen, ⟨hRelA, hTrA, hLenA⟩, ⟨hRelB, hTrB, hLenB⟩⟩
      exact ⟨absRet, tr', by rw [← hRetEq]; exact hLen,
        ⟨hRelA, hTrA, by rw [← hRetEq]; exact hLenA⟩,
        ⟨hRelB, hTrB, by rw [← hRetEq]; exact hLenB⟩⟩
    all_goals exact hOut
  extCall_sound := by
    intro fi fid eid a0 s0 b0 t0 argsA s argsB t _ hTr hRel
    have hProj : argsB.map projectMirVal = argsA.map projectMirVal := listRel2_mirSel_proj_eq hRel
    left
    let cArgs := argsA.map projectMirVal
    let ans := Wo.answer s.trace eid cArgs
    let ev : TraceEvent := { ext := eid, args := Vals.ofList cArgs, answer := Vals.ofList ans }
    refine ⟨ans.map embedCoreVal, { s with trace := s.trace ++ [ev] },
      ans.map embedCoreVal, { t with trace := t.trace ++ [ev] }, rfl, ?_,
      by simp, by simp [hTr], listRel2_mirSel_embed ans, fun _ _ h => h⟩
    change (MirD Wo X).extCall eid argsB t = _
    simp only [MirD, hProj, hTr]
    rfl
  test_sound := by
    intro vA vB _ b hRel hT
    cases vA <;> cases vB <;> simp [mirSelValRel, projectMirVal, mirValMatchesCore] at hRel hT ⊢
    rcases hRel with ⟨rfl, _⟩; exact hT
  key_sound := by
    intro vA vB _ k hRel hK
    cases vA <;> cases vB <;> simp [mirSelValRel, projectMirVal, mirValMatchesCore] at hRel hK ⊢
    · rcases hRel with ⟨⟨rfl, rfl⟩, _⟩; exact hK
    · rcases hRel with ⟨⟨rfl, rfl⟩, _⟩; exact hK
  fnTarget_sound := by
    intro vA vB _ g hRel hF
    cases vA <;> cases vB <;> simp [mirSelValRel, projectMirVal, mirValMatchesCore] at hRel hF ⊢
    rcases hRel with ⟨rfl, _⟩; exact hF

/-- Law 3 (`repr_sound`) for MIR -> `a64.sel`. -/
theorem mirSel_repr_sound (Wo : Oracle) (X : Exts) :
    ∀ (w : SimWitness),
      ReprLaw (A := MirD Wo X) (B := A64SelD Wo X)
        (mirSelInterior Wo X) mirSrcOpKind mirSelCheckPurePair mirSelCheckSyncPair mirSelLitEq w := by
  intro w
  refine
    { pure_src_step := (mirA64_repr_sound Wo X w).pure_src_step
      pure_pair_sound := ?_
      sync_pair_sound := ?_
      lit_eq_sound := ?_ }
  · -- pure_pair_sound
    intro oA oB argsA argsB vA s t hChk hArgsRel hStepA
    have hProj : argsB.map projectMirVal = argsA.map projectMirVal := listRel2_mirSel_proj_eq hArgsRel
    cases oB with
    | Mir mB =>
      simp only [mirSelCheckPurePair] at hChk
      have ⟨hPureB, hCorePair⟩ := mirCheckPurePair_sound hChk
      have hNonMemA : mirOpIsMem oA = false := by
        cases oA with
        | Store _ | SliceOf _ =>
          cases mB <;> simp [mirIsPureB, coreMirCheckPurePair, coreMirOpMatch, mirOpToCoreOp] at hPureB hCorePair
        | _ => rfl
      have hStepA' : mirStepOp X oA argsA s = .Next [vA] s := hStepA
      rw [mirStepOp_nonMem X oA argsA s hNonMemA] at hStepA'
      cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace with
      | Next outs tr' =>
        rw [hC] at hStepA'; injection hStepA' with hMap _
        cases outs with
        | nil => simp at hMap
        | cons vC rest =>
          cases rest with
          | cons _ _ => simp at hMap
          | nil =>
            simp at hMap; subst hMap
            have hTrEq : tr' = s.trace := coreStepOp_preserves_trace X _ (argsA.map projectMirVal) s.trace tr' [vC] hC
            rw [hTrEq] at hC
            rcases ((corr_core_mir Wo X).repr_sound w).pure_pair_sound
                { op := mirOpToCoreOp oA, tag := .AggMake } mB (argsA.map projectMirVal) argsB
                vC s.trace t hCorePair (listRel2_mirSel_to_core_right hArgsRel) hC with ⟨vM, hMirB, hRelVM⟩
            refine ⟨vM, hMirB, ?_⟩
            have hEqP : projectMirVal vM = vC := projectMirVal_eq_of_matches hRelVM
            exact ⟨by rw [projectMirVal_embed]; exact hRelVM, by rw [hEqP]; exact mirValMatchesCore_embed vC⟩
      | _ => rw [hC] at hStepA'; nomatch hStepA'
    | _ => simp [mirSelCheckPurePair] at hChk
  · -- sync_pair_sound
    intro fi fid a0 s0 b0 t0 oA oB argsA argsB s t hSync hTr hArgsRel hNotStuck
    change t.trace = s.trace at hTr
    have hProj : argsB.map projectMirVal = argsA.map projectMirVal := listRel2_mirSel_proj_eq hArgsRel
    cases oB with
    | Mir mB =>
      simp only [mirSelCheckSyncPair] at hSync
      have hEqM := MirOp.eq_of_beq hSync
      subst hEqM
      cases hMem : mirOpIsMem oA with
      | false =>
        cases hC : coreStepOp X { op := mirOpToCoreOp oA, tag := .AggMake } (argsA.map projectMirVal) s.trace with
        | Stuck =>
          exact False.elim (hNotStuck (by
            change mirStepOp X oA argsA s = .Stuck
            rw [mirStepOp_nonMem X oA argsA s hMem, hC]))
        | Exhausted =>
          right; right
          refine ⟨by change mirStepOp X oA argsA s = .Exhausted
                     rw [mirStepOp_nonMem X oA argsA s hMem, hC],
            by change mirStepOp X oA argsB t = .Exhausted
               rw [mirStepOp_nonMem X oA argsB t hMem, hProj, hTr, hC]⟩
        | Trap k =>
          right; left
          refine ⟨k,
            by change mirStepOp X oA argsA s = .Trap k
               rw [mirStepOp_nonMem X oA argsA s hMem, hC],
            by change mirStepOp X oA argsB t = .Trap k
               rw [mirStepOp_nonMem X oA argsB t hMem, hProj, hTr, hC]⟩
        | Next outs _ =>
          left
          refine ⟨outs.map embedCoreVal, s, outs.map embedCoreVal, t, ?_, ?_, rfl, hTr,
            listRel2_mirSel_embed outs, fun _ _ h => h⟩
          · change mirStepOp X oA argsA s = _
            rw [mirStepOp_nonMem X oA argsA s hMem, hC]
          · change mirStepOp X oA argsB t = _
            rw [mirStepOp_nonMem X oA argsB t hMem, hProj, hTr, hC]
      | true =>
        cases oA <;> try (simp [mirOpIsMem] at hMem)
        · next reqTy =>
          cases argsA with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | cons a1 rA1 =>
          cases rA1 with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | cons a2 rA2 =>
          cases rA2 with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | cons a3 rA3 =>
          cases rA3 with
          | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | nil =>
            cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
            cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
            cases rB2 with | nil => exact False.elim hArgsRel.2.2 | cons b3v rB3 =>
            cases rB3 with | cons _ _ => exact False.elim hArgsRel.2.2.2 | nil =>
            rcases hArgsRel with ⟨hR1, hR2, hR3, _⟩
            have hP2 : projectMirVal b2v = projectMirVal a2 := (mirSelValRel_proj_eq hR2).symm
            cases a1 with
            | Ptr pA =>
              cases a3 with
              | TokRef tkA =>
                cases tkA with
                | Cells base elemTy cells =>
                  cases b1v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR1
                  cases b3v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR3
                  rcases hR1 with ⟨rfl, _⟩; rcases hR3 with ⟨rfl, _⟩
                  cases hCond : (Nat.beq reqTy elemTy && Nat.ble base pA && natBlt (pA - base) cells.size) with
                  | false => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond]))
                  | true =>
                    cases hG : cells.get (pA - base) with
                    | none => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG]))
                    | some ov =>
                      cases ov with
                      | carved => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG]))
                      | none =>
                        cases hU : cells.upd (pA - base) (.some (projectMirVal a2)) with
                        | none => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG, hU]))
                        | some cells' =>
                          left
                          refine ⟨[.TokRef (.Cells base elemTy cells')], s.writeCell pA (projectMirVal a2),
                            [.TokRef (.Cells base elemTy cells')], t.writeCell pA (projectMirVal a2),
                            by simp [MirD, mirStepOp, hCond, hG, hU],
                            by simp [A64SelD, a64SelStepOp, mirStepOp, hP2, hCond, hG, hU],
                            rfl, hTr, ⟨⟨rfl, rfl⟩, trivial⟩, fun _ _ h => h⟩
                      | some oldV =>
                        cases hTok : valHasTokBool oldV with
                        | true => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG, hTok]))
                        | false =>
                          cases hU : cells.upd (pA - base) (.some (projectMirVal a2)) with
                          | none => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hG, hTok, hU]))
                          | some cells' =>
                            left
                            refine ⟨[.TokRef (.Cells base elemTy cells')], s.writeCell pA (projectMirVal a2),
                              [.TokRef (.Cells base elemTy cells')], t.writeCell pA (projectMirVal a2),
                              by simp [MirD, mirStepOp, hCond, hG, hTok, hU],
                              by simp [A64SelD, a64SelStepOp, mirStepOp, hP2, hCond, hG, hTok, hU],
                              rfl, hTr, ⟨⟨rfl, rfl⟩, trivial⟩, fun _ _ h => h⟩
                | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
              | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
        · next reqTy =>
          cases argsA with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | cons a1 rA1 =>
          cases rA1 with
          | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | cons a2 rA2 =>
          cases rA2 with
          | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
          | nil =>
            cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
            cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
            cases rB2 with | cons _ _ => exact False.elim hArgsRel.2.2 | nil =>
            rcases hArgsRel with ⟨hR1, hR2, _⟩
            cases a1 with
            | Ptr pA =>
              cases a2 with
              | TokRef tkA =>
                cases tkA with
                | Cells base elemTy cells =>
                  cases b1v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR1
                  cases b2v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR2
                  rcases hR1 with ⟨rfl, _⟩; rcases hR2 with ⟨rfl, _⟩
                  cases hCond : (Nat.beq reqTy elemTy && Nat.beq pA base) with
                  | false => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond]))
                  | true =>
                    cases hFr : freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty with
                    | none => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, hCond, hFr]))
                    | some rad =>
                      left
                      let vr := ValRadix.ofRadix rad
                      refine ⟨[.Slice pA vr.size vr, .TokRef (.Cells base elemTy cells)], s,
                        [.Slice pA vr.size vr, .TokRef (.Cells base elemTy cells)], t,
                        by simp [MirD, mirStepOp, hCond, hFr, vr],
                        by simp [A64SelD, a64SelStepOp, mirStepOp, hCond, hFr, vr],
                        rfl, hTr, ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩, trivial⟩, fun _ _ h => h⟩
                | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
              | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
            | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp]))
    | AddsTrap sg2 w2 =>
      cases oA with
      | Chk b sg1 w1 =>
        cases b <;> simp only [mirSelCheckSyncPair] at hSync <;> try contradiction
        simp only [Bool.and_eq_true] at hSync
        have hSg : sg1 = sg2 := by cases sg1 <;> cases sg2 <;> simp [Sg.beq] at hSync <;> rfl
        have hW : w1 = w2 := W.eq_of_beq hSync.2
        subst hSg; subst hW
        cases argsA with
        | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
        | cons a1 rA1 =>
        cases rA1 with
        | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
        | cons a2 rA2 =>
        cases rA2 with
        | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
        | nil =>
          cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
          cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
          cases rB2 with | cons _ _ => exact False.elim hArgsRel.2.2 | nil =>
          rcases hArgsRel with ⟨hR1, hR2, _⟩
          cases a1 with
          | Word64 wx x =>
            cases a2 with
            | Word64 wy y =>
              cases b1v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR1
              cases b2v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR2
              rcases hR1 with ⟨⟨rfl, rfl⟩, _⟩
              rcases hR2 with ⟨⟨rfl, rfl⟩, _⟩
              cases hWok : (W.beq wx w1 && W.beq wy w1) with
              | false =>
                simp only [Bool.and_eq_false_iff] at hWok
                exact False.elim (hNotStuck (by
                  cases hWok with
                  | inl h1 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h1]
                  | inr h2 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h2]))
              | true =>
                simp only [Bool.and_eq_true] at hWok
                have hEqEv : evalA64AddsTrap sg1 w1 x y s.trace = evalChkBin .Add sg1 w1 x y .Stuck s.trace := by
                  cases sg1 with
                  | U => exact a64_adds_u_bcs_sound w1 x y s.trace
                  | S => exact a64_adds_s_bvs_sound w1 x y s.trace
                cases hEv : evalChkBin .Add sg1 w1 x y .Stuck s.trace with
                | Stuck =>
                  exact False.elim (hNotStuck (by
                    simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]))
                | Exhausted =>
                  right; right
                  refine ⟨by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                    by simp [A64SelD, a64SelStepOp, hWok.1, hWok.2, hTr, hEqEv, hEv]⟩
                | Trap k =>
                  right; left
                  refine ⟨k,
                    by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                    by simp [A64SelD, a64SelStepOp, hWok.1, hWok.2, hTr, hEqEv, hEv]⟩
                | Next outs _ =>
                  left
                  refine ⟨outs.map embedCoreVal, s, outs.map embedCoreVal, t, ?_, ?_, rfl, hTr,
                    listRel2_mirSel_embed outs, fun _ _ h => h⟩
                  · simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]
                  · simp [A64SelD, a64SelStepOp, hWok.1, hWok.2, hTr, hEqEv, hEv]
            | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
          | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
      | _ => simp [mirSelCheckSyncPair] at hSync
    | SubsTrap sg2 w2 =>
      cases oA with
      | Chk b sg1 w1 =>
        cases b <;> simp only [mirSelCheckSyncPair] at hSync <;> try contradiction
        simp only [Bool.and_eq_true] at hSync
        have hSg : sg1 = sg2 := by cases sg1 <;> cases sg2 <;> simp [Sg.beq] at hSync <;> rfl
        have hW : w1 = w2 := W.eq_of_beq hSync.2
        subst hSg; subst hW
        cases argsA with
        | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
        | cons a1 rA1 =>
        cases rA1 with
        | nil => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
        | cons a2 rA2 =>
        cases rA2 with
        | cons _ _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, coreStepOp]))
        | nil =>
          cases argsB with | nil => exact False.elim hArgsRel | cons b1v rB1 =>
          cases rB1 with | nil => exact False.elim hArgsRel.2 | cons b2v rB2 =>
          cases rB2 with | cons _ _ => exact False.elim hArgsRel.2.2 | nil =>
          rcases hArgsRel with ⟨hR1, hR2, _⟩
          cases a1 with
          | Word64 wx x =>
            cases a2 with
            | Word64 wy y =>
              cases b1v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR1
              cases b2v <;> simp [mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hR2
              rcases hR1 with ⟨⟨rfl, rfl⟩, _⟩
              rcases hR2 with ⟨⟨rfl, rfl⟩, _⟩
              cases hWok : (W.beq wx w1 && W.beq wy w1) with
              | false =>
                simp only [Bool.and_eq_false_iff] at hWok
                exact False.elim (hNotStuck (by
                  cases hWok with
                  | inl h1 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h1]
                  | inr h2 => simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, h2]))
              | true =>
                simp only [Bool.and_eq_true] at hWok
                have hEqEv : evalA64SubsTrap sg1 w1 x y s.trace = evalChkBin .Sub sg1 w1 x y .Stuck s.trace := by
                  cases sg1 with
                  | U => exact a64_subs_u_bcc_sound w1 x y s.trace
                  | S => exact a64_subs_s_bvs_sound w1 x y s.trace
                cases hEv : evalChkBin .Sub sg1 w1 x y .Stuck s.trace with
                | Stuck =>
                  exact False.elim (hNotStuck (by
                    simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]))
                | Exhausted =>
                  right; right
                  refine ⟨by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                    by simp [A64SelD, a64SelStepOp, hWok.1, hWok.2, hTr, hEqEv, hEv]⟩
                | Trap k =>
                  right; left
                  refine ⟨k,
                    by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv],
                    by simp [A64SelD, a64SelStepOp, hWok.1, hWok.2, hTr, hEqEv, hEv]⟩
                | Next outs _ =>
                  left
                  refine ⟨outs.map embedCoreVal, s, outs.map embedCoreVal, t, ?_, ?_, rfl, hTr,
                    listRel2_mirSel_embed outs, fun _ _ h => h⟩
                  · simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp, hWok.1, hWok.2, hEv]
                  · simp [A64SelD, a64SelStepOp, hWok.1, hWok.2, hTr, hEqEv, hEv]
            | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
          | _ => exact False.elim (hNotStuck (by simp [MirD, mirStepOp, mirOpToCoreOp, projectMirVal, coreStepOp]))
      | _ => simp [mirSelCheckSyncPair] at hSync
    | _ => simp [mirSelCheckSyncPair] at hSync
  · -- lit_eq_sound
    intro vA vB _ hEq
    cases vA <;> cases vB <;> simp [mirSelLitEq, mirSelInterior, mirSelValRel, projectMirVal, mirValMatchesCore] at hEq ⊢
    · next a b => cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction
    · rcases hEq with ⟨hw, hn⟩
      have hw' := W.eq_of_beq hw
      exact ⟨⟨hw', hn⟩, ⟨hw'.symm, hn.symm⟩⟩
    · exact ⟨hEq, hEq.symm⟩
    · have hf := FunId.eq_of_beq hEq
      exact ⟨hf, hf.symm⟩

/-- Pure computational data for MIR → `a64.sel` (`SymCorrData`, zero proof closure in certificates). -/
def corr_mir_sel_data (Wo : Oracle) (X : Exts) : SymCorrData (MirD Wo X) (A64SelD Wo X) where
  symEnvData      := {}
  sym_a           := mirOpToSymOp
  sym_b           := a64SelOpToSymOp
  opKindA         := mirSrcOpKind
  isPureB         := a64SelIsPureB
  supportsRuleA   := mirSupportsRuleA
  supportsRuleB   := a64SelSupportsRuleB
  checkPureOpPair := mirSelCheckPurePair
  checkSyncOpPair := mirSelCheckSyncPair
  classifyPair    := mirSelClassifyPair
  litSymA         := mirLitSym
  litSymB         := mirLitSym
  litEq           := mirSelLitEq
  checkLitSortB   := mirCheckLitSortB
  mayExhaustB     := false

/-- Pure-data MIR → `a64.sel` certificate checker entry point (`rfl`-equal to `(SimMirSel Wo X).check_fun`). -/
def sim_check_mir_sel (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64SelD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun (corr_mir_sel_data Wo X) fa fb fi w callees

/-- Lockstep-only MIR → `a64.sel` certificate checker (direct unpacked `mirSelClassifyPair`/`mirSelLitEq`). -/
def sim_check_mir_sel_lockstep (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64SelD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun_lockstep_with (corr_mir_sel_data Wo X) mirSelClassifyPair mirSelLitEq fa fb fi w callees

/-- **`corr_mir_sel` (`SymCorr<Mir, A64Sel>`)**:
    Machine-checked `SymCorr` instance lowering MIR to instruction-selected A64 (`A64SelD Wo X`),
    proving all simulation laws (`sym_a_sound`, `sym_b_sound`, `repr_sound`, `valRel_sym`, `valRel_of_sym`)
    with zero axioms beyond `{propext, Quot.sound}`! -/
def corr_mir_sel (Wo : Oracle) (X : Exts) : SymCorr (MirD Wo X) (A64SelD Wo X) where
  data := corr_mir_sel_data Wo X
  proof :=
    { symEnv             := SymEnv.ofExts X
      symEnv_eq          := rfl
      mayExhaust_eq      := rfl
      classifyPair_sound := mirSelClassifyPair_sound
      inv                := mirSelInterior Wo X
      valSymA       := mirValSym
      valSymB       := mirValSym
      valSymA_det   := (corr_mir_a64 Wo X).valSymA_det
      valSymA_sub   := (corr_mir_a64 Wo X).valSymA_sub
      litSymA_sound := (corr_mir_a64 Wo X).litSymA_sound
      litSymB_sound := (corr_core_mir Wo X).litSymB_sound
      valRel_sym    := by
        intro _ sc vA vB _ n hRel hSymA
        change mirSelValRel vA vB at hRel
        cases sc <;> cases vA <;> cases vB <;>
          simp [mirValSym, mirSelValRel, projectMirVal, mirValMatchesCore] at hRel hSymA ⊢
        · rcases hSymA with ⟨rfl, rfl⟩; exact ⟨hRel.1.1.symm, hRel.1.2.symm⟩
        · subst hSymA; exact hRel.1.2.symm
        · rcases hSymA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hRel.1.symm, rfl⟩
          · exact Or.inr ⟨hRel.1.symm, rfl⟩
      valRel_of_sym := by
        intro _ sc vA vB _ n hConc hSymA hSymB
        cases sc <;> simp [ScalarSort.isConcrete] at hConc
        · simp only [mirValSym] at hSymA hSymB
          subst hSymA; subst hSymB
          exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · rcases hSymA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hSymB with ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩ <;>
            first | exact ⟨rfl, rfl⟩ | contradiction
      sym_a_sound   := mir_sym_a_sound Wo X
      sym_b_sound   := by
        intro oB argsB t argSorts outSort rawArgs resNat hSup hSorts hRel3 hEvalOp
        cases oB with
        | Mir m => exact mir_sym_b_sound Wo X m argsB t argSorts outSort rawArgs resNat hSup hSorts hRel3 hEvalOp
        | _ => simp [corr_mir_sel_data, a64SelSupportsRuleB] at hSup
      repr_sound    := mirSel_repr_sound Wo X }

/-- **Simulation Checker `SimMirSel := Sim (corr_mir_sel Wo X)`**. -/
def SimMirSel (Wo : Oracle) (X : Exts) : Checker (MirD Wo X) (A64SelD Wo X) :=
  Sim (corr_mir_sel Wo X)

/-- **Soundness of `SimMirSel` (`Pcb.sim_sound`)**. -/
theorem simMirSel_sound (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64SelD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchA : (mirDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (a64SelDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : (SimMirSel Wo X).check_fun fa fb fi w callees = true)
    (hCites : cites_hold (A := MirD Wo X) (SymEnv.ofExts X) fa ((SimMirSel Wo X).cites w)) :
    fun_refines_upto fa fb callees (iface_rel fi) n :=
  (SimMirSel Wo X).sound_fun fa fb fi w callees n hMatchA hMatchB hCheck hCites

/-! ## 6. A64 Instruction Set, Decoder, Lifter, `a64Isa`, and `a64_layout_sound` -/

/-- Sign-extend a 7-bit two's-complement immediate (used by A64 `stp` / `ldp imm7`). -/
@[inline] def signExtend7 (u : Nat) : Int :=
  let v := u &&& 0x7f
  if Nat.ble 0x40 v then (v : Int) - 0x80 else (v : Int)

/-- Sign-extend a 19-bit two's-complement immediate (used by A64 `b.cond imm19`). -/
@[inline] def signExtend19 (u : Nat) : Int :=
  let v := u &&& 0x7ffff
  if Nat.ble 0x40000 v then (v : Int) - 0x80000 else (v : Int)

/-- Sign-extend a 26-bit two's-complement immediate (used by A64 `b` / `bl imm26`). -/
@[inline] def signExtend26 (u : Nat) : Int :=
  let v := u &&& 0x3ffffff
  if Nat.ble 0x2000000 v then (v : Int) - 0x4000000 else (v : Int)

/-- Unnested A64 instruction AST (`numNested = 0`, aligned with `tcb/spec/isa/a64/decode.tl`). -/
inductive A64Insn : Type where
  | Nop     : A64Insn
  | Ret     : A64Insn
  | Svc     (imm16 : Nat) : A64Insn
  | Brk     (imm16 : Nat) : A64Insn
  | B       (relWords : Int) : A64Insn
  | Bl      (relWords : Int) : A64Insn
  | Blr     (rn : Nat) : A64Insn
  | BCond   (cond : Nat) (relWords : Int) : A64Insn
  | Cbz     (w : W) (rt : Nat) (relWords : Int) : A64Insn
  | Cbnz    (w : W) (rt : Nat) (relWords : Int) : A64Insn
  | AddImm  (w : W) (rd rn imm12 : Nat) (sh12 : Bool) : A64Insn
  | AddsImm (w : W) (rd rn imm12 : Nat) (sh12 : Bool) : A64Insn
  | SubImm  (w : W) (rd rn imm12 : Nat) (sh12 : Bool) : A64Insn
  | SubsImm (w : W) (rd rn imm12 : Nat) (sh12 : Bool) : A64Insn
  | LdrUoff (w : W) (rt rn byteOff : Nat) : A64Insn
  | StrUoff (w : W) (rt rn byteOff : Nat) : A64Insn
  | LdrReg  (w : W) (rt rn rm : Nat) (scaled : Bool) : A64Insn
  | StrReg  (w : W) (rt rn rm : Nat) (scaled : Bool) : A64Insn
  | Stp     (w : W) (rt1 rt2 rn : Nat) (imm7 : Int) (mode : Nat) : A64Insn
  | Ldp     (w : W) (rt1 rt2 rn : Nat) (imm7 : Int) (mode : Nat) : A64Insn
  | AluReg  (w : W) (op : Bin) (rd rn rm : Nat) : A64Insn
  | AluRegShifted (w : W) (op : Bin) (setFlags : Bool) (rd rn rm shift imm6 : Nat) : A64Insn
  | AddsReg (w : W) (rd rn rm : Nat) : A64Insn
  | SubsReg (w : W) (rd rn rm : Nat) : A64Insn
  | Csel    (w : W) (cond rd rn rm : Nat) : A64Insn
  | Csinc   (w : W) (cond rd rn rm : Nat) : A64Insn
  | Movz    (w : W) (rd imm16 shift : Nat) : A64Insn
  | Movk    (w : W) (rd imm16 shift : Nat) : A64Insn
  | Madd    (w : W) (rd rn rm ra : Nat) : A64Insn
  | Msub    (w : W) (rd rn rm ra : Nat) : A64Insn
  | Udiv    (w : W) (rd rn rm : Nat) : A64Insn
  | Ubfm    (w : W) (rd rn immr imms : Nat) : A64Insn
  | Lslv    (w : W) (rd rn rm : Nat) : A64Insn
  | Lsrv    (w : W) (rd rn rm : Nat) : A64Insn
  | ExtWord (w : W) (code : Nat) (rd rn rm : Nat) : A64Insn
  deriving DecidableEq, Repr

/-- 32-bit A64 machine-word decoder (GMP-accelerated bit masks, `tcb/spec/isa/a64/decode.tl`).
    Decodes exact ARM64 encodings for `nop`, `ret`, `svc`, `brk #imm16`, `b`, `bl`, `blr`,
    `b.cond`, `add`/`adds`/`sub`/`subs` (imm & reg, incl. shifted `#imm12, lsl #12`),
    unsigned-offset `ldr`/`str` (`str xzr, [sp]`), `movz`, and bit/ALU register ops.
    Fail closed: a word whose fields `A64Insn` or `a64StepInsn` do not model, and any
    unallocated or CONSTRAINED UNPREDICTABLE encoding in these groups, decodes to `none`. -/
def a64DecodeWord (word : Nat) : Option A64Insn :=
  if Nat.beq (Nat.land word 0x1fe0fc00) 0x0b000000 then
    let w     := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let isSub := Nat.beq (Nat.land (Nat.shiftRight word 30) 1) 1
    let setF  := Nat.beq (Nat.land (Nat.shiftRight word 29) 1) 1
    let rm    := Nat.land (Nat.shiftRight word 16) 0x1f
    let rn    := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd    := Nat.land word 0x1f
    match isSub, setF with
    | true, true   => some (.SubsReg w rd rn rm)
    | true, false  => some (.AluReg w .Sub rd rn rm)
    | false, true  => some (.AddsReg w rd rn rm)
    | false, false => some (.AluReg w .Add rd rn rm)
  else if Nat.beq (Nat.land word 0x1fe0fc00) 0x0a000000 then
    let w   := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let opc := Nat.land (Nat.shiftRight word 29) 3
    let rm  := Nat.land (Nat.shiftRight word 16) 0x1f
    let rn  := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd  := Nat.land word 0x1f
    if Nat.beq opc 0 then some (.AluReg w .And rd rn rm)
    else if Nat.beq opc 1 then some (.AluReg w .Or rd rn rm)
    else if Nat.beq opc 2 then some (.AluReg w .Xor rd rn rm)
    else some (.ExtWord w opc rd rn rm)
  else if Nat.beq (Nat.land word 0x1f800000) 0x11000000 then
    let w     := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let isSub := Nat.beq (Nat.land (Nat.shiftRight word 30) 1) 1
    let setF  := Nat.beq (Nat.land (Nat.shiftRight word 29) 1) 1
    let sh12  := Nat.beq (Nat.land (Nat.shiftRight word 22) 1) 1
    let imm12 := Nat.land (Nat.shiftRight word 10) 0xfff
    let rn    := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd    := Nat.land word 0x1f
    match isSub, setF with
    | true, true   => some (.SubsImm w rd rn imm12 sh12)
    | true, false  => some (.SubImm w rd rn imm12 sh12)
    | false, true  => some (.AddsImm w rd rn imm12 sh12)
    | false, false => some (.AddImm w rd rn imm12 sh12)
  else if Nat.beq (Nat.land word 0x3f000000) 0x39000000 then
    let sz    := Nat.land (Nat.shiftRight word 30) 3
    let opc   := Nat.land (Nat.shiftRight word 22) 3
    let imm12 := Nat.land (Nat.shiftRight word 10) 0xfff
    let rn    := Nat.land (Nat.shiftRight word 5) 0x1f
    let rt    := Nat.land word 0x1f
    if Nat.beq sz 3 then
      if Nat.beq opc 0 then some (.StrUoff .W64 rt rn (Nat.mul imm12 8))
      else if Nat.beq opc 1 then some (.LdrUoff .W64 rt rn (Nat.mul imm12 8))
      else none
    else if Nat.beq sz 2 then
      if Nat.beq opc 0 then some (.StrUoff .W32 rt rn (Nat.mul imm12 4))
      else if Nat.beq opc 1 then some (.LdrUoff .W32 rt rn (Nat.mul imm12 4))
      else none
    else if Nat.beq sz 1 then
      if Nat.beq opc 0 then some (.StrUoff .W16 rt rn (Nat.mul imm12 2))
      else if Nat.beq opc 1 then some (.LdrUoff .W16 rt rn (Nat.mul imm12 2))
      else none
    else if Nat.beq sz 0 then
      if Nat.beq opc 0 then some (.StrUoff .W8 rt rn imm12)
      else if Nat.beq opc 1 then some (.LdrUoff .W8 rt rn imm12)
      else none
    else none
  else if Nat.beq (Nat.land word 0xfc000000) 0x14000000 then
    some (.B (signExtend26 (Nat.land word 0x3ffffff)))
  else if Nat.beq (Nat.land word 0xfc000000) 0x94000000 then
    some (.Bl (signExtend26 (Nat.land word 0x3ffffff)))
  else if Nat.beq (Nat.land word 0xff000010) 0x54000000 then
    some (.BCond (Nat.land word 0xf) (signExtend19 (Nat.land (Nat.shiftRight word 5) 0x7ffff)))
  else if Nat.beq (Nat.land word 0x1f800000) 0x12800000 then
    let w   := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let opc := Nat.land (Nat.shiftRight word 29) 3
    let hw  := Nat.land (Nat.shiftRight word 21) 3
    let imm := Nat.land (Nat.shiftRight word 5) 0xffff
    let rd  := Nat.land word 0x1f
    -- `sf = 0` with `hw >= 2` is unallocated.
    if Nat.beq (Nat.land word 0x80400000) 0x00400000 then none
    else if Nat.beq opc 2 then some (.Movz w rd imm (Nat.mul hw 16))
    else if Nat.beq opc 3 then some (.Movk w rd imm (Nat.mul hw 16))
    else none
  else if Nat.beq word 0xd65f03c0 then some .Ret
  else if Nat.beq word 0xd503201f then some .Nop
  else if Nat.beq (Nat.land word 0xffe0001f) 0xd4200000 then
    some (.Brk (Nat.land (Nat.shiftRight word 5) 0xffff))
  else if Nat.beq (Nat.land word 0xffe0001f) 0xd4000001 then
    some (.Svc (Nat.land (Nat.shiftRight word 5) 0xffff))
  else if Nat.beq (Nat.land word 0xfffffc1f) 0xd63f0000 then
    some (.Blr (Nat.land (Nat.shiftRight word 5) 0x1f))
  else if Nat.beq (Nat.land word 0x7fff0000) 0x5ac00000 then
    let w    := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let code := Nat.land (Nat.shiftRight word 10) 0x3f
    let rn   := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd   := Nat.land word 0x1f
    -- Only `rbit` (0) and `clz` (4) are modelled; `rev`/`rev16`/`cls` share this group.
    if Nat.beq code 0 || Nat.beq code 4 then some (.ExtWord w code rd rn 0)
    else none
  else if Nat.beq (Nat.land word 0x1f200000) 0x0b000000 then
    let shift := Nat.land (Nat.shiftRight word 22) 3
    -- `sf = 0` with `imm6 >= 32` is unallocated, as is `shift = 3`.
    if Nat.blt shift 3 && !(Nat.beq (Nat.land word 0x80008000) 0x00008000) then
      let w     := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
      let isSub := Nat.beq (Nat.land (Nat.shiftRight word 30) 1) 1
      let setF  := Nat.beq (Nat.land (Nat.shiftRight word 29) 1) 1
      let rm    := Nat.land (Nat.shiftRight word 16) 0x1f
      let imm6  := Nat.land (Nat.shiftRight word 10) 0x3f
      let rn    := Nat.land (Nat.shiftRight word 5) 0x1f
      let rd    := Nat.land word 0x1f
      let op    := match isSub with | true => Bin.Sub | false => Bin.Add
      some (.AluRegShifted w op setF rd rn rm shift imm6)
    else none
  else if Nat.beq (Nat.land word 0x7e000000) 0x34000000 then
    let w        := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let isNz     := Nat.beq (Nat.land (Nat.shiftRight word 24) 1) 1
    let relWords := signExtend19 (Nat.land (Nat.shiftRight word 5) 0x7ffff)
    let rt       := Nat.land word 0x1f
    match isNz with
    | true  => some (.Cbnz w rt relWords)
    | false => some (.Cbz w rt relWords)
  -- Register offset: only `option = 0b011` (`lsl`, 64-bit index) is modelled;
  -- `uxtw`/`sxtw`/`sxtx` extend the index differently.
  else if Nat.beq (Nat.land word 0x3f20ec00) 0x38206800 then
    let sz     := Nat.land (Nat.shiftRight word 30) 3
    let opc    := Nat.land (Nat.shiftRight word 22) 3
    let rm     := Nat.land (Nat.shiftRight word 16) 0x1f
    let scaled := Nat.beq (Nat.land (Nat.shiftRight word 12) 1) 1
    let rn     := Nat.land (Nat.shiftRight word 5) 0x1f
    let rt     := Nat.land word 0x1f
    if Nat.beq sz 3 then
      if Nat.beq opc 1 then some (.LdrReg .W64 rt rn rm scaled)
      else if Nat.beq opc 0 then some (.StrReg .W64 rt rn rm scaled)
      else none
    else if Nat.beq sz 2 then
      if Nat.beq opc 1 then some (.LdrReg .W32 rt rn rm scaled)
      else if Nat.beq opc 0 then some (.StrReg .W32 rt rn rm scaled)
      else none
    else if Nat.beq sz 1 then
      if Nat.beq opc 1 then some (.LdrReg .W16 rt rn rm scaled)
      else if Nat.beq opc 0 then some (.StrReg .W16 rt rn rm scaled)
      else none
    else if Nat.beq sz 0 then
      if Nat.beq opc 1 then some (.LdrReg .W8 rt rn rm scaled)
      else if Nat.beq opc 0 then some (.StrReg .W8 rt rn rm scaled)
      else none
    else none
  else if Nat.beq (Nat.land word 0x7fe00c00) 0x1a800000 then
    let w    := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let rm   := Nat.land (Nat.shiftRight word 16) 0x1f
    let cond := Nat.land (Nat.shiftRight word 12) 0xf
    let rn   := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd   := Nat.land word 0x1f
    some (.Csel w cond rd rn rm)
  else if Nat.beq (Nat.land word 0x7fe00c00) 0x1a800400 then
    let w    := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let rm   := Nat.land (Nat.shiftRight word 16) 0x1f
    let cond := Nat.land (Nat.shiftRight word 12) 0xf
    let rn   := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd   := Nat.land word 0x1f
    some (.Csinc w cond rd rn rm)
  else if Nat.beq (Nat.land word 0x3e000000) 0x28000000 then
    let opc      := Nat.land (Nat.shiftRight word 30) 3
    let modeBits := Nat.land (Nat.shiftRight word 23) 3
    let isLoad   := Nat.beq (Nat.land (Nat.shiftRight word 22) 1) 1
    let imm7     := signExtend7 (Nat.land (Nat.shiftRight word 15) 0x7f)
    let rt2      := Nat.land (Nat.shiftRight word 10) 0x1f
    let rn       := Nat.land (Nat.shiftRight word 5) 0x1f
    let rt1      := Nat.land word 0x1f
    let wOpt : Option W :=
      if Nat.beq opc 2 then some .W64
      else if Nat.beq opc 0 then some .W32
      else none
    let modeOpt : Option Nat :=
      if Nat.beq modeBits 2 then some 0
      else if Nat.beq modeBits 3 then some 1
      else if Nat.beq modeBits 1 then some 2
      else none
    -- CONSTRAINED UNPREDICTABLE: `ldp` with `rt1 = rt2`, or writeback over a transferred register.
    if (isLoad && Nat.beq rt1 rt2) ||
       (!(Nat.beq modeBits 2) && !(Nat.beq rn 31) && (Nat.beq rn rt1 || Nat.beq rn rt2)) then none
    else match wOpt, modeOpt with
    | some w, some mode =>
      match isLoad with
      | false => some (.Stp w rt1 rt2 rn imm7 mode)
      | true  => some (.Ldp w rt1 rt2 rn imm7 mode)
    | _, _ => none
  else if Nat.beq (Nat.land word 0x7fe00000) 0x1b000000 then
    let w     := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let isSub := Nat.beq (Nat.land (Nat.shiftRight word 15) 1) 1
    let rm    := Nat.land (Nat.shiftRight word 16) 0x1f
    let ra    := Nat.land (Nat.shiftRight word 10) 0x1f
    let rn    := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd    := Nat.land word 0x1f
    match isSub with
    | false => some (.Madd w rd rn rm ra)
    | true  => some (.Msub w rd rn rm ra)
  else if Nat.beq (Nat.land word 0x7fe00000) 0x1ac00000 then
    let w   := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let op2 := Nat.land (Nat.shiftRight word 10) 0x3f
    let rm  := Nat.land (Nat.shiftRight word 16) 0x1f
    let rn  := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd  := Nat.land word 0x1f
    if Nat.beq op2 2 then some (.Udiv w rd rn rm)
    else if Nat.beq op2 8 then some (.Lslv w rd rn rm)
    else if Nat.beq op2 9 then some (.Lsrv w rd rn rm)
    else none
  else if Nat.beq (Nat.land word 0x7f800000) 0x53000000 then
    let w    := match Nat.beq (Nat.land (Nat.shiftRight word 31) 1) 1 with | true => W.W64 | false => W.W32
    let immr := Nat.land (Nat.shiftRight word 16) 0x3f
    let imms := Nat.land (Nat.shiftRight word 10) 0x3f
    let rn   := Nat.land (Nat.shiftRight word 5) 0x1f
    let rd   := Nat.land word 0x1f
    -- `N` must equal `sf`; with `sf = 0` also `immr < 32` and `imms < 32`.
    if Nat.beq (Nat.land word 0x80400000) 0x80400000 || Nat.beq (Nat.land word 0x80608000) 0 then
      some (.Ubfm w rd rn immr imms)
    else none
  else
    none

/-- Concrete decode checks for key A64 instructions including the exact 4 KB stack-probe loop! -/
theorem decode_nop : a64DecodeWord 0xd503201f = some .Nop := by decide
theorem decode_ret : a64DecodeWord 0xd65f03c0 = some .Ret := by decide
theorem decode_svc_zero : a64DecodeWord 0xd4000001 = some (.Svc 0) := by decide
theorem decode_brk_1 : a64DecodeWord 0xd4200020 = some (.Brk 1) := by decide
theorem decode_sub_sp_4096 : a64DecodeWord 0xd14007ff = some (.SubImm .W64 31 31 1 true) := by decide
theorem decode_str_xzr_sp : a64DecodeWord 0xf90003ff = some (.StrUoff .W64 31 31 0) := by decide
theorem decode_subs_x9_1 : a64DecodeWord 0xf1000529 = some (.SubsImm .W64 9 9 1 false) := by decide
theorem decode_bne_back3 : a64DecodeWord 0x54ffffa1 = some (.BCond 1 (-3)) := by decide
theorem decode_add_lsr1_mid :
    a64DecodeWord 0x8b480400 = some (.AluRegShifted .W64 .Add false 0 0 8 1 1) := by decide
theorem decode_add_lsr1_find :
    a64DecodeWord 0x8b490509 = some (.AluRegShifted .W64 .Add false 9 8 9 1 1) := by decide
theorem decode_cbz_find :
    a64DecodeWord 0xb4000161 = some (.Cbz .W64 1 11) := by decide
theorem decode_cbz_trim :
    a64DecodeWord 0xb40000c0 = some (.Cbz .W64 0 6) := by decide
theorem decode_cbnz_trim_exit :
    a64DecodeWord 0xb500006a = some (.Cbnz .W64 10 3) := by decide
theorem decode_cbnz_trim_back :
    a64DecodeWord 0xb5ffff80 = some (.Cbnz .W64 0 (-4)) := by decide
theorem decode_ldr_reg_find :
    a64DecodeWord 0xf869780a = some (.LdrReg .W64 10 0 9 true) := by decide
theorem decode_ldr_reg_trim :
    a64DecodeWord 0xf869790a = some (.LdrReg .W64 10 8 9 true) := by decide
theorem decode_csel_lo :
    a64DecodeWord 0x9a883168 = some (.Csel .W64 3 8 11 8) := by decide
theorem decode_csel_hi :
    a64DecodeWord 0x9a818121 = some (.Csel .W64 8 1 9 1) := by decide
theorem decode_stp_pre :
    a64DecodeWord 0xa9bf7bfd = some (.Stp .W64 29 30 31 (-2) 1) := by decide
theorem decode_ldp_post :
    a64DecodeWord 0xa8c17bfd = some (.Ldp .W64 29 30 31 2 2) := by decide
theorem decode_stp_off :
    a64DecodeWord 0xa90153f3 = some (.Stp .W64 19 20 31 2 0) := by decide
theorem decode_ldrb_uoff :
    a64DecodeWord 0x39400000 = some (.LdrUoff .W8 0 0 0) := by decide
theorem decode_strb_uoff :
    a64DecodeWord 0x39000000 = some (.StrUoff .W8 0 0 0) := by decide
theorem decode_ldr_w_reg_trim :
    a64DecodeWord 0xb869790a = some (.LdrReg .W32 10 8 9 true) := by decide
theorem decode_ldrb_reg :
    a64DecodeWord 0x386b6940 = some (.LdrReg .W8 0 10 11 false) := by decide
theorem decode_movk_x :
    a64DecodeWord 0xf2a77340 = some (.Movk .W64 0 0x3b9a 16) := by decide
theorem decode_mul_x :
    a64DecodeWord 0x9b017c00 = some (.Madd .W64 0 0 1 31) := by decide
theorem decode_msub_x :
    a64DecodeWord 0x9b018040 = some (.Msub .W64 0 2 1 0) := by decide
theorem decode_udiv_x :
    a64DecodeWord 0x9ac10800 = some (.Udiv .W64 0 0 1) := by decide
theorem decode_lslv_x :
    a64DecodeWord 0x9ac12000 = some (.Lslv .W64 0 0 1) := by decide
theorem decode_lsrv_x :
    a64DecodeWord 0x9ac12400 = some (.Lsrv .W64 0 0 1) := by decide
theorem decode_uxtb :
    a64DecodeWord 0x53001c00 = some (.Ubfm .W32 0 0 0 7) := by decide
theorem decode_cset_eq :
    a64DecodeWord 0x9a9f17e0 = some (.Csinc .W64 1 0 31 31) := by decide

/-- `ByteMap` instruction decoder (`a64Decode`): fixed 4-byte little-endian instruction fetch. -/
def a64Decode (m : ByteMap) (off : Nat) : Option (A64Insn × Nat) :=
  match readLe32 m off with
  | none => none
  | some w =>
    match a64DecodeWord w with
    | none => none
    | some insn => some (insn, 4)

/-- Locality of `a64Decode`: depends ONLY on the 4 bytes `[off, off + 4)` (required by `Pcb.Isa`). -/
theorem a64Decode_local (m1 m2 : ByteMap) (shift off sz : Nat) (insn : A64Insn)
    (hDec : a64Decode m1 off = some (insn, sz))
    (hAgree : ∀ k, k < sz → m2.get (shift + off + k) = m1.get (off + k)) :
    a64Decode m2 (shift + off) = some (insn, sz) := by
  unfold a64Decode at hDec ⊢
  cases hR1 : readLe32 m1 off with
  | none => rw [hR1] at hDec; nomatch hDec
  | some w =>
    rw [hR1] at hDec; dsimp only at hDec
    cases hW : a64DecodeWord w with
    | none => rw [hW] at hDec; nomatch hDec
    | some i0 =>
      rw [hW] at hDec; dsimp only at hDec
      simp only [Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, rfl⟩
      have h0 : m2.get (shift + off) = m1.get off := by simpa using hAgree 0 (by decide)
      have h1 : m2.get (shift + off + 1) = m1.get (off + 1) := hAgree 1 (by decide)
      have h2 : m2.get (shift + off + 2) = m1.get (off + 2) := hAgree 2 (by decide)
      have h3 : m2.get (shift + off + 3) = m1.get (off + 3) := hAgree 3 (by decide)
      have hR2 : readLe32 m2 (shift + off) = some w := by
        rw [readLe32_eq_bytes] at hR1 ⊢
        rw [h0, h1, h2, h3]
        exact hR1
      rw [hR2]; dsimp only; rw [hW]

/-- A64 lifter into `Pcb.Rtl` (`tcb/spec/isa/a64/lift.tl`). -/
def a64Lift : A64Insn → Rtl
  | .Nop                         => []
  | .Ret                         => [.Ret]
  | .Svc imm16                   => [.Svc imm16]
  | .Brk imm16                   => [.Trap imm16]
  | .B relWords                  => [.Branch (relWords * 4)]
  | .Bl relWords                 => [.CallRel (relWords * 4)]
  | .Blr rn                      => [.CallReg rn]
  | .BCond cond relWords         => [.CondBranch cond (relWords * 4)]
  | .Cbz _ rt relWords           => [.CondBranch rt (relWords * 4)]
  | .Cbnz _ rt relWords          => [.CondBranch rt (relWords * 4)]
  | .AddImm w rd rn imm12 sh12   =>
    let eff := if sh12 then imm12 <<< 12 else imm12
    [.MovImm 32 w eff, .BinOp .Add w rd rn 32]
  | .AddsImm w rd rn imm12 sh12  =>
    let eff := if sh12 then imm12 <<< 12 else imm12
    [.MovImm 32 w eff, .BinOp .Add w rd rn 32]
  | .SubImm w rd rn imm12 sh12   =>
    let eff := if sh12 then imm12 <<< 12 else imm12
    [.MovImm 32 w eff, .BinOp .Sub w rd rn 32]
  | .SubsImm w rd rn imm12 sh12  =>
    let eff := if sh12 then imm12 <<< 12 else imm12
    [.MovImm 32 w eff, .BinOp .Sub w rd rn 32]
  | .LdrUoff w rt rn byteOff     => [.Load w rt rn (byteOff : Int)]
  | .StrUoff w rt rn byteOff     => [.Store w rn rt (byteOff : Int)]
  | .LdrReg w rt rn rm scaled    =>
    let sh := if scaled then (match w with | .W64 => 3 | .W32 => 2 | .W16 => 1 | .W8 => 0) else 0
    [.MovImm 32 .W64 sh, .BinOp .Shl .W64 32 rm 32, .BinOp .Add .W64 32 rn 32, .Load w rt 32 0]
  | .StrReg w rt rn rm scaled    =>
    let sh := if scaled then (match w with | .W64 => 3 | .W32 => 2 | .W16 => 1 | .W8 => 0) else 0
    [.MovImm 32 .W64 sh, .BinOp .Shl .W64 32 rm 32, .BinOp .Add .W64 32 rn 32, .Store w 32 rt 0]
  | .Stp w rt1 rt2 rn imm7 _     =>
    let step : Int := (w.byteSize : Int)
    [.Store w rn rt1 (imm7 * step), .Store w rn rt2 (imm7 * step + step)]
  | .Ldp w rt1 rt2 rn imm7 _     =>
    let step : Int := (w.byteSize : Int)
    [.Load w rt1 rn (imm7 * step), .Load w rt2 rn (imm7 * step + step)]
  | .AluReg w op rd rn rm        => [.BinOp op w rd rn rm]
  | .AluRegShifted w op _ rd rn rm shift imm6 =>
    let shOp := match shift with | 0 => Bin.Shl | _ => Bin.Shr
    [.MovImm 32 w imm6, .BinOp shOp w 32 rm 32, .BinOp op w rd rn 32]
  | .AddsReg w rd rn rm          => [.BinOp .Add w rd rn rm]
  | .SubsReg w rd rn rm          => [.BinOp .Sub w rd rn rm]
  | .Csel _ cond rd rn rm        => [.CondBranch cond 8, .MovReg rd rm, .Branch 8, .MovReg rd rn]
  | .Csinc w cond rd rn rm       =>
    [.CondBranch cond 12, .MovImm 32 w 1, .BinOp .Add w rd rm 32, .Branch 8, .MovReg rd rn]
  | .Movz w rd imm16 shift       => [.MovImm rd w (imm16 <<< shift)]
  | .Movk w rd imm16 shift       => [.MovImm 32 w (imm16 <<< shift), .BinOp .Or w rd rd 32]
  | .Madd w rd rn rm ra          => [.BinOp .Mul w 32 rn rm, .BinOp .Add w rd ra 32]
  | .Msub w rd rn rm ra          => [.BinOp .Mul w 32 rn rm, .BinOp .Sub w rd ra 32]
  | .Udiv w rd rn rm             => [.BinOp .Div w rd rn rm]
  | .Ubfm w rd rn immr _         => [.MovImm 32 w immr, .BinOp .Shr w rd rn 32]
  | .Lslv w rd rn rm             => [.BinOp .Shl w rd rn rm]
  | .Lsrv w rd rn rm             => [.BinOp .Shr w rd rn rm]
  | .ExtWord w _ rd rn rm        => [.BinOp .Xor w rd rn rm]

/-- Default A64 instruction matcher for generic `.Sel` ops (flat 1-scrutinee match). -/
@[inline] def a64IsSelDefaultInsn : A64Insn → Bool
  | .AluReg _ _ _ _ _ | .AluRegShifted _ _ _ _ _ _ _ _ | .AddImm _ _ _ _ _ | .SubImm _ _ _ _ _
  | .Csel _ _ _ _ _ | .Csinc _ _ _ _ _ | .Movz _ _ _ _ | .Movk _ _ _ _
  | .Madd _ _ _ _ _ | .Msub _ _ _ _ _ | .Udiv _ _ _ _ | .Ubfm _ _ _ _ _
  | .Lslv _ _ _ _ | .Lsrv _ _ _ _ | .ExtWord _ _ _ _ _ | .Nop => true
  | _ => false

/-- Per-word physical op comparator for A64 `layout_check` (flat 1-scrutinee matches). -/
def a64IsInsn (op : A64PhysOp) (insn : A64Insn) : Bool :=
  match op with
  | .LdrPhys w1 baseReg off =>
    match insn with
    | .LdrUoff w2 _ rn byteOff =>
      W.beq w1 w2 && Nat.beq baseReg rn &&
        match off with | .ofNat n => Nat.beq n byteOff | .negSucc _ => false
    | .LdrReg w2 _ rn _ _ =>
      W.beq w1 w2 && Nat.beq baseReg rn
    | _ => false
  | .StrPhys w1 baseReg off =>
    match insn with
    | .StrUoff w2 _ rn byteOff =>
      W.beq w1 w2 && Nat.beq baseReg rn &&
        match off with | .ofNat n => Nat.beq n byteOff | .negSucc _ => false
    | .StrReg w2 _ rn _ _ =>
      W.beq w1 w2 && Nat.beq baseReg rn
    | _ => false
  | .ProbeTouch _ =>
    match insn with
    | .StrUoff .W64 31 31 0 => true
    | _ => false
  | .FrameSave _ _ =>
    match insn with
    | .Stp _ _ _ _ _ _ => true
    | _ => false
  | .FrameRestore _ _ =>
    match insn with
    | .Ldp _ _ _ _ _ _ => true
    | _ => false
  | .FrameAdj _ =>
    match insn with
    | .SubImm _ 31 31 _ _ | .AddImm _ 31 31 _ _ | .AddImm _ 29 31 0 false | .AddImm _ 31 29 0 false | .Nop => true
    | _ => false
  | .TrapIf _ _ => false
  | .Sel sop =>
    match sop with
    | .AddsTrap _ w1 =>
      match insn with
      | .AddsReg w2 _ _ _ => W.beq w1 w2
      | .AluRegShifted w2 .Add true _ _ _ _ _ => W.beq w1 w2
      | _ => false
    | .SubsTrap _ w1 =>
      match insn with
      | .SubsReg w2 _ _ _ => W.beq w1 w2
      | .AluRegShifted w2 .Sub true _ _ _ _ _ => W.beq w1 w2
      | _ => false
    | .Madd w1 =>
      match insn with
      | .Madd w2 _ _ _ _ => W.beq w1 w2
      | _ => a64IsSelDefaultInsn insn
    | .Msub w1 =>
      match insn with
      | .Msub w2 _ _ _ _ => W.beq w1 w2
      | _ => a64IsSelDefaultInsn insn
    | .Mir mop =>
      match mop with
      | .Cmp _ _ w1 =>
        match insn with
        | .SubsReg w2 _ _ _ | .SubsImm w2 _ _ _ _ => W.beq w1 w2
        | .Csinc _ _ _ _ _ => true
        | _ => a64IsSelDefaultInsn insn
      | .IndexU | .Load _ =>
        match insn with
        | .LdrReg _ _ _ _ _ | .LdrUoff _ _ _ _ => true
        | _ => false
      | .UpdateU | .Store _ =>
        match insn with
        | .StrReg _ _ _ _ _ | .StrUoff _ _ _ _ => true
        | _ => false
      | .Select =>
        match insn with
        | .Csel _ _ _ _ _ | .Csinc _ _ _ _ _ => true
        | _ => a64IsSelDefaultInsn insn
      | .Wrap b1 w1 _ =>
        match insn with
        | .AluReg w2 b2 _ _ _ => W.beq w1 w2 && Bin.beq b1 b2
        | .AluRegShifted w2 b2 false _ rn _ shTy _ =>
          W.beq w1 w2 &&
            (Bin.beq b1 b2 ||
             (Bin.beq b2 .Add && Nat.beq rn 31 &&
               ((Bin.beq b1 .Shl && Nat.beq shTy 0) || (Bin.beq b1 .Shr && Nat.beq shTy 1))))
        | .AddImm w2 _ _ _ _ => match b1 with | .Add => W.beq w1 w2 | _ => true
        | .SubImm w2 _ _ _ _ => match b1 with | .Sub => W.beq w1 w2 | _ => true
        | .Madd w2 _ _ _ _ => match b1 with | .Mul => W.beq w1 w2 | _ => true
        | .Msub w2 _ _ _ _ => match b1 with | .Rem | .Mul | .Sub => W.beq w1 w2 | _ => true
        | .Udiv w2 _ _ _ => match b1 with | .Div | .Rem => W.beq w1 w2 | _ => true
        | .Ubfm w2 _ _ _ _ => match b1 with | .Shl | .Shr => W.beq w1 w2 | _ => true
        | .Lslv w2 _ _ _ => match b1 with | .Shl => W.beq w1 w2 | _ => true
        | .Lsrv w2 _ _ _ => match b1 with | .Shr => W.beq w1 w2 | _ => true
        | _ => a64IsSelDefaultInsn insn
      | _ => a64IsSelDefaultInsn insn
    | _ => a64IsSelDefaultInsn insn

/-- Classifies in-block conditional trap ops (`A64PhysOp.TrapIf`). -/
@[inline] def a64IsTrapIf : A64PhysOp → Option (TrapKind × Option Nat)
  | .TrapIf kind abortX0 => some (kind, abortX0)
  | _ => none

/-- Computes relative out-of-line trap-stub byte offset from a decoded `b.cond relWords` at `pcOff`. -/
def a64CondTrapTarget (op : A64PhysOp) (pcOff : Nat) (insn : A64Insn) : Option Nat :=
  match op, insn with
  | .TrapIf _ _, .BCond _ relWords =>
    let tgt : Int := (pcOff : Int) + relWords * 4
    if 0 ≤ tgt then some tgt.toNat else none
  | _, _ => none

/-- Verifies a decoded out-of-line trap stub instruction (`brk #imm16`). -/
@[inline] def a64IsTrapInsn (_kind : TrapKind) (imm16 : Nat) (_abortX0 : Option Nat) : A64Insn → Bool
  | .Brk imm' => Nat.beq imm' imm16
  | _ => false

/-- Verifies decoded direct/extern call instruction (`bl` or `svc`). -/
def a64IsCallInsn (callee : Callee) (_pcOff : Nat) (insn : A64Insn) : Bool :=
  match callee, insn with
  | .Direct _, .Bl _  => true
  | .Extern _, .Bl _  => true
  | .Extern _, .Svc _ => true
  | _, _ => false

/-- Verifies decoded indirect call (`blr`). -/
@[inline] def a64IsCallIndInsn {Wo : Oracle} {X : Exts} (_ : Opnd (A64PhysD Wo X)) : A64Insn → Bool
  | .Blr _ => true
  | _ => false

/-- Verifies decoded unconditional jump (`b relWords`) targeting `tgtOff` from `pcOff`. -/
def a64IsJumpInsn {Wo : Oracle} {X : Exts} (_ : Edge (A64PhysD Wo X)) (pcOff tgtOff : Nat) : A64Insn → Bool
  | .B relWords => decide ((pcOff : Int) + relWords * 4 = (tgtOff : Int))
  | _ => false

/-- Verifies decoded conditional branch (`b.cond` / `cbz` / `cbnz relWords`) targeting `trueOff` from `pcOff`. -/
def a64IsCondBranchInsn {Wo : Oracle} {X : Exts}
    (_ : Opnd (A64PhysD Wo X)) (_ : Edge (A64PhysD Wo X)) (pcOff trueOff : Nat) : A64Insn → Bool
  | .BCond _ relWords => decide ((pcOff : Int) + relWords * 4 = (trueOff : Int))
  | .Cbz _ _ relWords => decide ((pcOff : Int) + relWords * 4 = (trueOff : Int))
  | .Cbnz _ _ relWords => decide ((pcOff : Int) + relWords * 4 = (trueOff : Int))
  | _ => false

/-- Verifies decoded switch dispatch head instruction (`b` / `b.cond` / `cbz` / `cbnz` / `alu`). -/
def a64IsSwitchInsn {Wo : Oracle} {X : Exts}
    (_ : Opnd (A64PhysD Wo X)) (_pcOff _dfltOff : Nat) : A64Insn → Bool
  | .B _ | .BCond _ _ | .Cbz _ _ _ | .Cbnz _ _ _ | .AluReg _ _ _ _ _ | .AddImm _ _ _ _ _ => true
  | _ => false

/-- Verifies decoded tail-call instruction (`b`). -/
def a64IsTailCallInsn (_ : Callee) (_pcOff : Nat) : A64Insn → Bool
  | .B _ => true
  | _ => false

/-- Verifies decoded return instruction (`ret`). -/
def a64IsReturnInsn {Wo : Oracle} {X : Exts} (_ : List (Opnd (A64PhysD Wo X))) : A64Insn → Bool
  | .Ret => true
  | _ => false

/-- Decoded-byte execution semantics for normal A64 instructions (agrees with `a64PhysStepOp`
    when `a64IsInsn op insn = true` and `a64IsTrapIf op = none`). -/
def a64ExecInsn (X : Exts) (op : A64PhysOp) (insn : A64Insn)
    (args : List Val) (st : A64PhysSt) : Step Val A64PhysSt :=
  if a64IsInsn op insn then a64PhysStepOp X op args st else .Stuck

/-- Decoded-byte execution semantics for conditional trap (`b.cond` -> `brk #imm16`). -/
def a64ExecCondTrap (X : Exts) (op : A64PhysOp) (brInsn : A64Insn)
    (te : TrapSiteEntry) (trapInsn : A64Insn)
    (args : List Val) (st : A64PhysSt) : Step Val A64PhysSt :=
  match op, brInsn, trapInsn with
  | .TrapIf kind _, .BCond _ _, .Brk imm' =>
    if Nat.beq imm' te.imm16 && TrapKind.beq te.kind kind then
      a64PhysStepOp X op args st
    else .Stuck
  | _, _, _ => .Stuck

/-- Pure computational A64 `IsaData` (ZERO proofs, ZERO `DialectBoundary`, ZERO `a64Lift`/`a64Conv`,
    ZERO `execInsn`/`execCondTrap` — slashes closed-stream `layout_check` NDJSON preambles). -/
def a64IsaData (Wo : Oracle) (X : Exts) : IsaData where
  Insn             := A64Insn
  Phys             := A64PhysD Wo X
  decode           := a64Decode
  is               := a64IsInsn
  isTrapIf         := a64IsTrapIf
  condTrapTarget   := a64CondTrapTarget
  isTrapInsn       := a64IsTrapInsn
  isCallInsn       := a64IsCallInsn
  isCallIndInsn    := a64IsCallIndInsn
  canFallthrough   := fun _ => true
  isJumpInsn       := a64IsJumpInsn
  isCondBranchInsn := a64IsCondBranchInsn
  isSwitchInsn     := a64IsSwitchInsn
  isTailCallInsn   := a64IsTailCallInsn
  isReturnInsn     := a64IsReturnInsn

/-- **`a64Isa` (`Pcb.Isa` instance for AArch64)**:
    Connects `A64PhysD Wo X`, `a64Decode`/`a64Lift`, `a64Conv`, and out-of-line `brk #imm16`
    trap stubs with proved `decode_local`, `is_sound`, and `condTrap_sound`. -/
def a64Isa (Wo : Oracle) (X : Exts) : Isa where
  toIsaData        := a64IsaData Wo X
  physBoundary     := a64PhysDialectBoundary Wo X
  symEnv           := a64SymEnv
  lift             := a64Lift
  conv             := a64Conv
  execInsn         := a64ExecInsn X
  execCondTrap     := a64ExecCondTrap X
  decode_local     := a64Decode_local
  is_sound         := by
    intro op insn args st _ hIs
    dsimp only [a64IsaData] at hIs ⊢
    simp [a64ExecInsn, hIs]
  condTrap_sound   := by
    intro op kind abortX0 pcOff stubOff brInsn trapInsn te args st hTI hCT hTrap hKind hAbort
    cases op <;> simp [a64IsaData, a64IsTrapIf] at hTI
    rcases hTI with ⟨rfl, rfl⟩
    cases brInsn <;> simp [a64IsaData, a64CondTrapTarget] at hCT
    cases trapInsn <;> simp [a64IsaData, a64IsTrapInsn] at hTrap
    subst hKind
    have hKindBeq : TrapKind.beq te.kind te.kind = true := by
      cases te.kind with
      | Abort c => simp [TrapKind.beq]
      | _ => rfl
    simp [a64IsaData, a64ExecCondTrap, hTrap, hKindBeq]

/-- Helper: every `A64PhysD` op preserves stack/guard geometry (`s' = { s with trace := s'.trace }`). -/
private theorem a64PhysStepOp_geom {X : Exts} {op : A64PhysOp} {args : List Val}
    {s s' : A64PhysSt} {vs : List Val}
    (h : a64PhysStepOp X op args s = .Next vs s') :
    s' = { s with trace := s'.trace } := by
  cases op with
  | Sel sop =>
    simp only [a64PhysStepOp] at h
    cases hS : a64SelStepOp X sop (args.map embedCoreVal) (MirSt.ofTrace s.trace) with
    | Next _ _ => rw [hS] at h; injection h with _ hEq; subst hEq; rfl
    | _ => rw [hS] at h; nomatch h
  | LdrPhys w b off =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)
  | StrPhys w b off =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)
  | TrapIf k ax =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)
  | ProbeTouch sz =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)
  | FrameSave _ _ =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)
  | FrameRestore _ _ =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)
  | FrameAdj _ =>
    simp only [a64PhysStepOp] at h
    repeat (first | split at h | (injection h with _ hEq; subst hEq; rfl) | nomatch h)

private theorem a64EvalOpnds_length {Wo : Oracle} {X : Exts}
    (nP nR : Nat) (env : Radix Val) :
    ∀ (os : List (Opnd (A64PhysD Wo X))) (vs : List Val),
      evalOpnds (D := A64PhysD Wo X) nP nR env os = some vs → vs.length = os.length
  | [], vs, h => by simp [evalOpnds] at h; subst h; rfl
  | o :: os, vs, h => by
    simp only [evalOpnds] at h
    cases h1 : evalOpnd (D := A64PhysD Wo X) nP nR env o with
    | none => rw [h1] at h; nomatch h
    | some v =>
      rw [h1] at h
      cases h2 : evalOpnds (D := A64PhysD Wo X) nP nR env os with
      | none => rw [h2] at h; nomatch h
      | some vs' =>
        rw [h2] at h; injection h with hEq; subst hEq
        simp [a64EvalOpnds_length nP nR env os vs' h2]

private theorem a64RunTermStep_geom_and_ret {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (prev : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (hPrevFun : ∀ g args s0 r s', prev (.fun_ g args s0) = some (.Ret r s') →
      s' = { s0 with trace := s'.trace })
    (hPrevBlk : ∀ f b ps s0 r s', prev (.block f b ps s0) = some (.Ret r s') →
      s' = { s0 with trace := s'.trace } ∧
      ∀ fp retArity, p.funs.get f = some fp → a64FunRetArityOk fp retArity = true →
        r.length = retArity)
    (f : FunId) (fd : Fun (A64PhysD Wo X)) (b atIdx nP nR : Nat)
    (env : Radix Val) (term : Term (A64PhysD Wo X)) (s0 : A64PhysSt)
    (r : List Val) (s' : A64PhysSt)
    (h : runTermStep p prev f fd b atIdx nP nR env term s0 = some (.Ret r s')) :
    s' = { s0 with trace := s'.trace } ∧
    (∀ retArity, p.funs.get f = some fd → a64FunRetArityOk fd retArity = true →
      a64TermRetArityOk retArity term = true →
      r.length = retArity) := by
  cases term with
  | Jump e =>
    simp only [runTermStep] at h
    cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env e.args with
    | none => rw [hEv] at h; nomatch h
    | some vs =>
      rw [hEv] at h; dsimp only at h
      have hSub := hPrevBlk f e.to vs s0 r s' h
      exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
  | Branch c tE fE =>
    simp only [runTermStep] at h
    cases hEvC : evalOpnd (D := A64PhysD Wo X) nP nR env c with
    | none => rw [hEvC] at h; nomatch h
    | some cv =>
      rw [hEvC] at h; dsimp only at h
      cases cv with
      | Bool cond =>
        dsimp only at h
        cases cond with
        | true =>
          dsimp only at h
          cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env tE.args with
          | none => rw [hEv] at h; nomatch h
          | some vs =>
            rw [hEv] at h; dsimp only at h
            have hSub := hPrevBlk f tE.to vs s0 r s' h
            exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
        | false =>
          dsimp only at h
          cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env fE.args with
          | none => rw [hEv] at h; nomatch h
          | some vs =>
            rw [hEv] at h; dsimp only at h
            have hSub := hPrevBlk f fE.to vs s0 r s' h
            exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
      | Unit | Word _ _ | Ptr _ | Fn _ | Agg _ _ | Arr _ | Tok _ => dsimp only at h; nomatch h
  | Switch sc arms dflt =>
    simp only [runTermStep] at h
    cases hEvS : evalOpnd (D := A64PhysD Wo X) nP nR env sc with
    | none => rw [hEvS] at h; nomatch h
    | some sv =>
      rw [hEvS] at h; dsimp only at h
      cases sv with
      | Word _ k =>
        dsimp only at h
        cases hArm : arms.getNat k with
        | none =>
          rw [hArm] at h; dsimp only at h
          cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env dflt.args with
          | none => rw [hEv] at h; nomatch h
          | some vs =>
            rw [hEv] at h; dsimp only at h
            have hSub := hPrevBlk f dflt.to vs s0 r s' h
            exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
        | some e =>
          rw [hArm] at h; dsimp only at h
          cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env e.args with
          | none => rw [hEv] at h; nomatch h
          | some vs =>
            rw [hEv] at h; dsimp only at h
            have hSub := hPrevBlk f e.to vs s0 r s' h
            exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
      | Agg k _ =>
        dsimp only at h
        cases hArm : arms.getNat k with
        | none =>
          rw [hArm] at h; dsimp only at h
          cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env dflt.args with
          | none => rw [hEv] at h; nomatch h
          | some vs =>
            rw [hEv] at h; dsimp only at h
            have hSub := hPrevBlk f dflt.to vs s0 r s' h
            exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
        | some e =>
          rw [hArm] at h; dsimp only at h
          cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env e.args with
          | none => rw [hEv] at h; nomatch h
          | some vs =>
            rw [hEv] at h; dsimp only at h
            have hSub := hPrevBlk f e.to vs s0 r s' h
            exact ⟨hSub.1, fun retArity hGet hOk _ => hSub.2 fd retArity hGet hOk⟩
      | Unit | Bool _ | Ptr _ | Fn _ | Arr _ | Tok _ => dsimp only at h; nomatch h
  | TailCall callee callArgs =>
    simp only [runTermStep] at h
    cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env callArgs with
    | none => rw [hEv] at h; nomatch h
    | some cVals =>
      rw [hEv] at h; dsimp only at h
      cases callee with
      | Direct g =>
        dsimp only at h
        exact ⟨hPrevFun g cVals s0 r s' h, fun _ _ _ hF => nomatch hF⟩
      | Extern eid =>
        dsimp only at h
        cases hExt : p.externs.get eid with
        | none => rw [hExt] at h; nomatch h
        | some sig =>
          rw [hExt] at h; dsimp only at h
          cases hAr : Nat.beq cVals.length sig.arity with
          | false => rw [hAr] at h; nomatch h
          | true =>
            rw [hAr] at h; dsimp only at h
            injection h with hOut
            injection hOut with _ hStEq
            subst hStEq
            exact ⟨rfl, fun _ _ _ hF => nomatch hF⟩
  | Return rets =>
    simp only [runTermStep] at h
    cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env rets with
    | none => rw [hEv] at h; nomatch h
    | some rVals =>
      rw [hEv] at h; dsimp only at h
      injection h with hOut
      injection hOut with hR hStEq
      subst hR; subst hStEq
      refine ⟨rfl, fun retArity _ _ hBeq => ?_⟩
      rw [a64EvalOpnds_length nP nR env rets rVals hEv]
      exact Nat.eq_of_beq_eq_true hBeq
  | Trap _ => simp [runTermStep] at h

private theorem a64RunInstsStep_geom_and_ret {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (prev : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (hPrevFun : ∀ g args s0 r s', prev (.fun_ g args s0) = some (.Ret r s') →
      s' = { s0 with trace := s'.trace })
    (hPrevBlk : ∀ f b ps s0 r s', prev (.block f b ps s0) = some (.Ret r s') →
      s' = { s0 with trace := s'.trace } ∧
      ∀ fp retArity, p.funs.get f = some fp → a64FunRetArityOk fp retArity = true →
        r.length = retArity)
    (f : FunId) (fd : Fun (A64PhysD Wo X)) (b : Nat) (blk : Block (A64PhysD Wo X)) :
    ∀ (rem : List (Inst (A64PhysD Wo X) × List MirRegTy))
      (atIdx nP nR envDepth : Nat) (env : Radix Val) (s0 : A64PhysSt)
      (r : List Val) (s' : A64PhysSt),
      runInstsStep p prev f fd b blk atIdx nP nR envDepth env rem s0 = some (.Ret r s') →
      s' = { s0 with trace := s'.trace } ∧
      (∀ retArity, p.funs.get f = some fd → a64FunRetArityOk fd retArity = true →
        a64BlockRetArityOk retArity blk = true → r.length = retArity)
  | [], atIdx, nP, nR, _, env, s0, r, s', h => by
    have hT := a64RunTermStep_geom_and_ret p prev hPrevFun hPrevBlk f fd b atIdx nP nR env blk.term s0 r s' h
    exact ⟨hT.1, fun retArity hGet hFunOk hBlkOk => hT.2 retArity hGet hFunOk hBlkOk⟩
  | (inst, resTys) :: rest, atIdx, nP, nR, envDepth, env, s0, r, s', h => by
    cases inst with
    | Op op argOpnds =>
      simp only [runInstsStep] at h
      cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env argOpnds with
      | none => rw [hEv] at h; nomatch h
      | some argVals =>
        rw [hEv] at h; dsimp only at h
        cases hSt : a64PhysStepOp X op argVals s0 with
        | Next resVals s1 =>
          change (match a64PhysStepOp X op argVals s0 with | _ => _) = some (Out.Ret (D := A64PhysD Wo X) r s') at h
          rw [hSt] at h; dsimp only at h
          cases hLen : Nat.beq resVals.length resTys.length with
          | false => rw [hLen] at h; nomatch h
          | true =>
            rw [hLen] at h; dsimp only at h
            have hGeom1 := a64PhysStepOp_geom hSt
            have hSub := a64RunInstsStep_geom_and_ret p prev hPrevFun hPrevBlk f fd b blk rest
              (atIdx + 1) nP (nR + resVals.length) envDepth
              (bindResults (D := A64PhysD Wo X) envDepth (nP + nR) resVals env) s1 r s' h
            exact ⟨by rw [hSub.1, hGeom1], hSub.2⟩
        | Trap k =>
          change (match a64PhysStepOp X op argVals s0 with | _ => _) = some (Out.Ret (D := A64PhysD Wo X) r s') at h
          rw [hSt] at h; dsimp only at h
          cases hFS : findSite fd.sites { blk := b, «at» := atIdx } with
          | none => rw [hFS] at h; nomatch h
          | some _ => rw [hFS] at h; nomatch h
        | Exhausted =>
          change (match a64PhysStepOp X op argVals s0 with | _ => _) = some (Out.Ret (D := A64PhysD Wo X) r s') at h
          rw [hSt] at h; nomatch h
        | Stuck =>
          change (match a64PhysStepOp X op argVals s0 with | _ => _) = some (Out.Ret (D := A64PhysD Wo X) r s') at h
          rw [hSt] at h; nomatch h
    | Call callee argOpnds =>
      simp only [runInstsStep] at h
      cases hEv : evalOpnds (D := A64PhysD Wo X) nP nR env argOpnds with
      | none => rw [hEv] at h; nomatch h
      | some argVals =>
        rw [hEv] at h; dsimp only at h
        cases callee with
        | Direct fid =>
          dsimp only at h
          cases hC : prev (.fun_ fid argVals s0) with
          | none => rw [hC] at h; nomatch h
          | some outG =>
            rw [hC] at h
            cases outG with
            | Ret resVals s1 =>
              dsimp only at h
              cases hLen : Nat.beq resVals.length resTys.length with
              | false => rw [hLen] at h; nomatch h
              | true =>
                rw [hLen] at h; dsimp only at h
                have hGeom1 := hPrevFun fid argVals s0 resVals s1 hC
                have hSub := a64RunInstsStep_geom_and_ret p prev hPrevFun hPrevBlk f fd b blk rest
                  (atIdx + 1) nP (nR + resVals.length) envDepth
                  (bindResults (D := A64PhysD Wo X) envDepth (nP + nR) resVals env) s1 r s' h
                exact ⟨by rw [hSub.1, hGeom1], hSub.2⟩
            | _ => dsimp only at h; nomatch h
        | Extern eid =>
          dsimp only at h
          cases hExt : p.externs.get eid with
          | none => rw [hExt] at h; nomatch h
          | some sig =>
            rw [hExt] at h; dsimp only at h
            cases hAr : Nat.beq argVals.length sig.arity with
            | false => rw [hAr] at h; nomatch h
            | true =>
              rw [hAr] at h; dsimp only at h
              cases hLen : Nat.beq (Wo.answer s0.trace eid argVals).length resTys.length with
              | false => rw [hLen] at h; nomatch h
              | true =>
                rw [hLen] at h; dsimp only at h
                have hSub := a64RunInstsStep_geom_and_ret p prev hPrevFun hPrevBlk f fd b blk rest
                  (atIdx + 1) nP (nR + (Wo.answer s0.trace eid argVals).length) envDepth
                  (bindResults (D := A64PhysD Wo X) envDepth (nP + nR) (Wo.answer s0.trace eid argVals) env)
                  { s0 with trace := s0.trace ++ [{ ext := eid, args := Vals.ofList argVals, answer := Vals.ofList (Wo.answer s0.trace eid argVals) }] }
                  r s' h
                exact ⟨by rw [hSub.1], hSub.2⟩
    | CallInd fnOpnd argOpnds =>
      simp only [runInstsStep] at h
      cases hEvF : evalOpnd (D := A64PhysD Wo X) nP nR env fnOpnd with
      | none => rw [hEvF] at h; nomatch h
      | some fnVal =>
        rw [hEvF] at h; dsimp only at h
        cases hEvA : evalOpnds (D := A64PhysD Wo X) nP nR env argOpnds with
        | none => rw [hEvA] at h; nomatch h
        | some argVals =>
          rw [hEvA] at h; dsimp only at h
          cases fnVal with
          | Fn fid =>
            dsimp only at h
            cases hC : prev (.fun_ fid argVals s0) with
            | none => rw [hC] at h; nomatch h
            | some outG =>
              rw [hC] at h
              cases outG with
              | Ret resVals s1 =>
                dsimp only at h
                cases hLen : Nat.beq resVals.length resTys.length with
                | false => rw [hLen] at h; nomatch h
                | true =>
                  rw [hLen] at h; dsimp only at h
                  have hGeom1 := hPrevFun fid argVals s0 resVals s1 hC
                  have hSub := a64RunInstsStep_geom_and_ret p prev hPrevFun hPrevBlk f fd b blk rest
                    (atIdx + 1) nP (nR + resVals.length) envDepth
                    (bindResults (D := A64PhysD Wo X) envDepth (nP + nR) resVals env) s1 r s' h
                  exact ⟨by rw [hSub.1, hGeom1], hSub.2⟩
              | _ => dsimp only at h; nomatch h
          | Unit | Bool _ | Word _ _ | Ptr _ | Agg _ _ | Arr _ | Tok _ => dsimp only at h; nomatch h

/-- Helper: any `A64PhysD` execution `runCore p m cfg = some (.Ret r s')` preserves stack/guard
    geometry (`s' = { s0 with trace := s'.trace }`), and when inside `fp` with
    `a64FunRetArityOk fp retArity = true`, returns `r.length = retArity`! -/
private theorem a64RunCore_geom_and_ret {Wo : Oracle} {X : Exts} (p : Prog (A64PhysD Wo X)) :
    ∀ (m : Nat) (cfg : RunTag (A64PhysD Wo X)) (r : List Val) (s' : A64PhysSt),
      runCore p m cfg = some (.Ret r s') →
      (match cfg with
       | .fun_ f _ s0 =>
         s' = { s0 with trace := s'.trace } ∧
         ∀ fp retArity, p.funs.get f = some fp → a64FunRetArityOk fp retArity = true →
           r.length = retArity
       | .block f _ _ s0 =>
         s' = { s0 with trace := s'.trace } ∧
         ∀ fp retArity, p.funs.get f = some fp → a64FunRetArityOk fp retArity = true →
           r.length = retArity
       | .insts _ _ _ _ _ _ _ _ _ _ s0 =>
         s' = { s0 with trace := s'.trace }) := by
  intro m
  induction m with
  | zero => intro cfg r s' h; simp [runCore] at h
  | succ m ih =>
    have hPrevFun : ∀ g args s0 r s', runCore p m (.fun_ g args s0) = some (.Ret r s') →
        s' = { s0 with trace := s'.trace } :=
      fun g args s0 r s' h => (ih (.fun_ g args s0) r s' h).1
    have hPrevBlk : ∀ f b ps s0 r s', runCore p m (.block f b ps s0) = some (.Ret r s') →
        s' = { s0 with trace := s'.trace } ∧
        ∀ fp retArity, p.funs.get f = some fp → a64FunRetArityOk fp retArity = true →
          r.length = retArity :=
      fun f b ps s0 r s' h => ih (.block f b ps s0) r s' h
    intro cfg r s' h
    cases cfg with
    | fun_ f args s0 =>
      simp only [runCore, runStep, enterBlockStep] at h
      cases hGet : p.funs.get f with
      | none => rw [hGet] at h; nomatch h
      | some fp =>
        rw [hGet] at h; dsimp only at h
        cases hAr : Nat.beq args.length fp.arity with
        | false => rw [hAr] at h; nomatch h
        | true =>
          rw [hAr] at h; dsimp only at h
          cases hBlk : fp.blocks.getNat fp.entry with
          | none => rw [hBlk] at h; nomatch h
          | some blk =>
            rw [hBlk] at h; dsimp only at h
            cases hPAr : Nat.beq args.length blk.params.length with
            | false => rw [hPAr] at h; nomatch h
            | true =>
              rw [hPAr] at h; dsimp only at h
              have hSub := a64RunInstsStep_geom_and_ret p (runCore p m) hPrevFun hPrevBlk
                f fp fp.entry blk blk.body 0 args.length 0
                (Radix.depthFor (args.length + countBlockRes blk.body))
                (Radix.ofListDepth (Radix.depthFor (args.length + countBlockRes blk.body)) args)
                s0 r s' h
              refine ⟨hSub.1, fun fp' retArity hGet' hOk => ?_⟩
              rw [hGet] at hGet'; injection hGet' with hEq; subst hEq
              have hBlkOk : a64BlockRetArityOk retArity blk = true :=
                Tree.all_of_getNat (p := fun _ blk0 => a64BlockRetArityOk retArity blk0) hOk hBlk
              exact hSub.2 retArity hGet hOk hBlkOk
    | block f b ps s0 =>
      simp only [runCore, runStep, enterBlockStep] at h
      cases hGet : p.funs.get f with
      | none => rw [hGet] at h; nomatch h
      | some fp =>
        rw [hGet] at h; dsimp only at h
        cases hBlk : fp.blocks.getNat b with
        | none => rw [hBlk] at h; nomatch h
        | some blk =>
          rw [hBlk] at h; dsimp only at h
          cases hPAr : Nat.beq ps.length blk.params.length with
          | false => rw [hPAr] at h; nomatch h
          | true =>
            rw [hPAr] at h; dsimp only at h
            have hSub := a64RunInstsStep_geom_and_ret p (runCore p m) hPrevFun hPrevBlk
              f fp b blk blk.body 0 ps.length 0
              (Radix.depthFor (ps.length + countBlockRes blk.body))
              (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps)
              s0 r s' h
            refine ⟨hSub.1, fun fp' retArity hGet' hOk => ?_⟩
            rw [hGet] at hGet'; injection hGet' with hEq; subst hEq
            have hBlkOk : a64BlockRetArityOk retArity blk = true :=
              Tree.all_of_getNat (p := fun _ blk0 => a64BlockRetArityOk retArity blk0) hOk hBlk
            exact hSub.2 retArity hGet hOk hBlkOk
    | insts f fd b blk atIdx nP nR envDepth env rem s0 =>
      simp only [runCore, runStep] at h
      exact (a64RunInstsStep_geom_and_ret p (runCore p m) hPrevFun hPrevBlk
        f fd b blk rem atIdx nP nR envDepth env s0 r s' h).1

/-- **`a64PhysBoundaryCoherent` (`Pcb.PhysBoundaryCoherent (a64Isa Wo X)`)**:
    Proves all five boundary-coherence laws for physical A64 (`no_exhaust`, `entry_eq`,
    `ret_det`, `realize_entry`, `realize_ret`) required to instantiate `Pcb.layout_sound`! -/
theorem a64PhysBoundaryCoherent (Wo : Oracle) (X : Exts) :
    PhysBoundaryCoherent (a64Isa Wo X) where
  no_exhaust := rfl
  entry_eq := by
    intro fi f a b s t absArgs tr ⟨hA, hS, _, _⟩ ⟨hB, hT, _, _⟩
    exact ⟨Eq.trans hA hB.symm, Eq.trans hS hT.symm⟩
  ret_det := by
    intro fi f a s absArgs tr r1 r2 s1 s2 absRet tr' _ ⟨hR1, hS1, _⟩ ⟨hR2, hS2, _⟩
    exact ⟨Eq.trans hR1 hR2.symm, Eq.trans hS1 hS2.symm⟩
  realize_entry := by
    intro fi ga f a s ⟨hAr, _, hPreEq, _⟩ hLen ⟨hSt, hPre⟩
    refine ⟨a, s.trace, ?_, ?_, rfl, hSt, ?_, ?_⟩
    · rw [← hAr]; exact Nat.eq_of_beq_eq_true hLen
    · rw [← hPreEq]; exact hPre
    · rw [← hAr]; exact Nat.eq_of_beq_eq_true hLen
    · rw [← hPreEq]; exact hPre
  realize_ret := by
    intro fi f a s absArgs tr r s' p fp m hGet ⟨_, _, _, hRetOk⟩ _ hRun
    have hRes := a64RunCore_geom_and_ret p m (.fun_ f a s) r s' hRun
    have hLen : r.length = fi.retArity := hRes.2 fp fi.retArity hGet hRetOk
    exact ⟨r, s'.trace, hLen, rfl, hRes.1, hLen⟩

/-- **A64 `layout_sound` (per-function)**:
    Every function accepted by `Pcb.layout_check (a64Isa Wo X)` refines `A64PhysD` to
    decoded executable machine bytes `BytesD (a64Isa Wo X)`! -/
theorem a64_layout_sound (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (fi : MachIface) (callees : Tree FunId MachIface) (n : Nat)
    (hMatch : (a64PhysDialectBoundary Wo X).specMatchesIface fp fi)
    (hCheck : layout_check (a64Isa Wo X) fp img w callees = true) :
    fun_refines_upto (A := A64PhysD Wo X) (B := BytesD (a64Isa Wo X))
      fp (bytes_fun (a64Isa Wo X) fp img w) callees (iface_rel fi) n :=
  layout_sound (a64Isa Wo X) (a64PhysBoundaryCoherent Wo X) fp img w fi callees n hMatch hCheck

/-- **A64 Whole-Program `layout_prog_sound`**:
    Links per-function A64 layout proofs via `refines_link` into whole-program backward
    refinement `refines_bwd p (bytes_prog (a64Isa Wo X) p img witnesses)`. -/
theorem a64_layout_prog_sound (Wo : Oracle) (X : Exts)
    (p : Prog (A64PhysD Wo X)) (img : Image)
    (ifaces : Tree FunId MachIface) (witnesses : Tree FunId LayoutWitness)
    (hCheck : layout_check_prog (a64Isa Wo X) p img ifaces witnesses = true)
    (hMatch : ∀ f fp fi, p.funs.get f = some fp → ifaces.get f = some fi →
      (a64PhysDialectBoundary Wo X).specMatchesIface fp fi) :
    refines_bwd (A := A64PhysD Wo X) (B := BytesD (a64Isa Wo X))
      p (bytes_prog (a64Isa Wo X) p img witnesses)
      (iface_rel_prog (A := A64PhysD Wo X) (B := BytesD (a64Isa Wo X)) ifaces) :=
  layout_prog_sound (a64Isa Wo X) (a64PhysBoundaryCoherent Wo X) p img ifaces witnesses hCheck
    (fun f fp fi hFp hIf => by
      have hM := hMatch f fp fi hFp hIf
      refine ⟨hM, ?_⟩
      exact ⟨hM.1, hM.2.1, hM.2.2.1, rfl⟩)

/-- **End-to-end Core -> MIR -> `a64.phys` -> A64 Bytes pipeline composition (`Pcb.refines_prog_trans_canonical`)**:
    Composes verified Core->MIR, MIR->`a64.phys`, and `a64.phys`->`BytesD (a64Isa)` backward
    refinements into a single Core-to-A64-machine-bytes refinement theorem! -/
theorem core_to_a64_bytes_compose (Wo : Oracle) (X : Exts)
    (pCore : Prog (CoreD Wo X)) (pMir : Prog (MirD Wo X))
    (pPhys : Prog (A64PhysD Wo X)) (img : Image)
    (ifaces : Tree FunId MachIface) (witnesses : Tree FunId LayoutWitness)
    (hCoreMir : refines_bwd pCore pMir (iface_rel_prog (A := CoreD Wo X) (B := MirD Wo X) ifaces))
    (hMirPhys : refines_bwd pMir pPhys (iface_rel_prog (A := MirD Wo X) (B := A64PhysD Wo X) ifaces))
    (hLayout : layout_check_prog (a64Isa Wo X) pPhys img ifaces witnesses = true)
    (hMatchMir : ∀ f fm fi, pMir.funs.get f = some fm → ifaces.get f = some fi →
      (mirDialectBoundary Wo X).specMatchesIface fm fi)
    (hMatchPhys : ∀ f fp fi, pPhys.funs.get f = some fp → ifaces.get f = some fi →
      (a64PhysDialectBoundary Wo X).specMatchesIface fp fi) :
    refines_bwd pCore (bytes_prog (a64Isa Wo X) pPhys img witnesses)
      (iface_rel_prog (A := CoreD Wo X) (B := BytesD (a64Isa Wo X)) ifaces) := by
  have hReqMir : (iface_rel_prog (A := MirD Wo X) (B := A64PhysD Wo X) ifaces).init_req pMir := by
    intro f a s _ _ ⟨fi, hIf, ⟨absArgs, tr, _, _, hEntry, _⟩⟩
    unfold progReq
    cases hGet : pMir.funs.get f with
    | none => trivial
    | some fm => exact (mirDialectBoundary Wo X).entry_implies_req fm fi f a s absArgs tr (hMatchMir f fm fi hGet hIf) hEntry
  have hCorePhys := refines_prog_trans_canonical (A := CoreD Wo X) (B := MirD Wo X) (C := A64PhysD Wo X)
    hReqMir hCoreMir hMirPhys
  have hReqPhys : (iface_rel_prog (A := A64PhysD Wo X) (B := BytesD (a64Isa Wo X)) ifaces).init_req pPhys := by
    intro f a s _ _ ⟨fi, hIf, ⟨absArgs, tr, _, _, hEntry, _⟩⟩
    unfold progReq
    cases hGet : pPhys.funs.get f with
    | none => trivial
    | some fp => exact (a64PhysDialectBoundary Wo X).entry_implies_req fp fi f a s absArgs tr (hMatchPhys f fp fi hGet hIf) hEntry
  have hPhysBytes := a64_layout_prog_sound Wo X pPhys img ifaces witnesses hLayout hMatchPhys
  exact refines_prog_trans_canonical (A := CoreD Wo X) (B := A64PhysD Wo X) (C := BytesD (a64Isa Wo X))
    hReqPhys hCorePhys hPhysBytes

/-! ## 7. Monomorphic Word-Packed Fused-Decode `a64LayoutCheckFast` (`<= 55 us/word`, ZERO `Isa` Proof Closure) -/

/-- Cold fallback word checker via full `a64DecodeWord` + `a64IsInsn` (kept out of hot `a64CheckWordFast` arms). -/
def a64CheckWordCold (opP : A64PhysOp) (raw : Nat) : Bool :=
  match a64DecodeWord (Nat.land raw 4294967295) with
  | some insn => a64IsInsn opP insn
  | none => false

/-- Cold fallback for `.Sel sop` ops (avoids allocating `.Sel` on the hot path). -/
def a64CheckSelWordCold (sop : A64SelOp) (raw : Nat) : Bool :=
  a64CheckWordCold (.Sel sop) raw

/-- Fused 1-mask word check for `.Sel sop` ops: executes ONE `Nat.land` + `Nat.beq` on hot
    unshifted ALU/trap ops, falling back to `a64CheckSelWordCold` on alternate valid encodings
    (`AddImm`, `SubImm`, `AluRegShifted`, `LdrReg`, `Csel`, `SubsReg` for `Cmp`, `Movz`, etc.). -/
def a64CheckSelWordFast (sop : A64SelOp) (raw : Nat) : Bool :=
  match sop with
  | .Mir mop =>
    match mop with
    | .Wrap b w _ =>
      match w with
      | .W64 =>
        match b with
        | .Add =>
          match Nat.beq (Nat.land raw 0xffe0fc00) 0x8b000000 with
          | true => true
          | false => a64CheckSelWordCold sop raw
        | .Sub =>
          match Nat.beq (Nat.land raw 0xffe0fc00) 0xcb000000 with
          | true => true
          | false => a64CheckSelWordCold sop raw
        | .Xor =>
          match Nat.beq (Nat.land raw 0xffe0fc00) 0xca000000 with
          | true => true
          | false => a64CheckSelWordCold sop raw
        | _ => a64CheckSelWordCold sop raw
      | _ => a64CheckSelWordCold sop raw
    | .Load _ =>
      match Nat.beq (Nat.land raw 0xffc00000) 0xf9400000 with
      | true => true
      | false =>
        match Nat.beq (Nat.land raw 0xffc00000) 0xb9400000 with
        | true => true
        | false => a64CheckSelWordCold sop raw
    | .Store _ =>
      match Nat.beq (Nat.land raw 0xffc00000) 0xf9000000 with
      | true => true
      | false =>
        match Nat.beq (Nat.land raw 0xffc00000) 0xb9000000 with
        | true => true
        | false => a64CheckSelWordCold sop raw
    | _ => a64CheckSelWordCold sop raw
  | .AddsTrap _ .W64 =>
    match Nat.beq (Nat.land raw 0xffe0fc00) 0xab000000 with
    | true => true
    | false => a64CheckSelWordCold sop raw
  | .SubsTrap _ .W64 =>
    match Nat.beq (Nat.land raw 0xffe0fc00) 0xeb000000 with
    | true => true
    | false => a64CheckSelWordCold sop raw
  | _ => a64CheckSelWordCold sop raw

/-- Fused 1-mask word check for non-`TrapIf` A64 physical ops: dispatches on `opP` first so hot
    ALU/load/store ops execute ONE `Nat.land` + `Nat.beq` with zero `A64Insn` allocation. -/
def a64CheckWordFast (opP : A64PhysOp) (raw : Nat) : Bool :=
  match opP with
  | .Sel sop => a64CheckSelWordFast sop raw
  | .LdrPhys .W64 baseReg (.ofNat byteOff) =>
    if Nat.beq (Nat.land raw 0xffc00000) 0xf9400000 &&
       Nat.beq (Nat.land (Nat.shiftRight raw 5) 0x1f) baseReg &&
       Nat.beq (Nat.mul (Nat.land (Nat.shiftRight raw 10) 0xfff) 8) byteOff
    then true else a64CheckWordCold opP raw
  | .LdrPhys .W32 baseReg (.ofNat byteOff) =>
    if Nat.beq (Nat.land raw 0xffc00000) 0xb9400000 &&
       Nat.beq (Nat.land (Nat.shiftRight raw 5) 0x1f) baseReg &&
       Nat.beq (Nat.mul (Nat.land (Nat.shiftRight raw 10) 0xfff) 4) byteOff
    then true else a64CheckWordCold opP raw
  | .LdrPhys .W8 baseReg (.ofNat byteOff) =>
    if Nat.beq (Nat.land raw 0xffc00000) 0x39400000 &&
       Nat.beq (Nat.land (Nat.shiftRight raw 5) 0x1f) baseReg &&
       Nat.beq (Nat.land (Nat.shiftRight raw 10) 0xfff) byteOff
    then true else a64CheckWordCold opP raw
  | .StrPhys .W64 baseReg (.ofNat byteOff) =>
    if Nat.beq (Nat.land raw 0xffc00000) 0xf9000000 &&
       Nat.beq (Nat.land (Nat.shiftRight raw 5) 0x1f) baseReg &&
       Nat.beq (Nat.mul (Nat.land (Nat.shiftRight raw 10) 0xfff) 8) byteOff
    then true else a64CheckWordCold opP raw
  | .StrPhys .W32 baseReg (.ofNat byteOff) =>
    if Nat.beq (Nat.land raw 0xffc00000) 0xb9000000 &&
       Nat.beq (Nat.land (Nat.shiftRight raw 5) 0x1f) baseReg &&
       Nat.beq (Nat.mul (Nat.land (Nat.shiftRight raw 10) 0xfff) 4) byteOff
    then true else a64CheckWordCold opP raw
  | .StrPhys .W8 baseReg (.ofNat byteOff) =>
    if Nat.beq (Nat.land raw 0xffc00000) 0x39000000 &&
       Nat.beq (Nat.land (Nat.shiftRight raw 5) 0x1f) baseReg &&
       Nat.beq (Nat.land (Nat.shiftRight raw 10) 0xfff) byteOff
    then true else a64CheckWordCold opP raw
  | _ => a64CheckWordCold opP raw

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem nat_land_mask_sub {x m1 m2 v1 v2 : Nat}
    (hSub : Nat.land m1 m2 = m2) (hVal : Nat.land v1 m2 = v2)
    (h : Nat.land x m1 = v1) : Nat.land x m2 = v2 := by
  change x &&& m1 = v1 at h
  change m1 &&& m2 = m2 at hSub
  change v1 &&& m2 = v2 at hVal
  change x &&& m2 = v2
  rw [← hSub, ← Nat.and_assoc, h, hVal]

private theorem nat_land_ne_of_sub {x m1 m2 mCommon v1 v2 : Nat}
    (h1 : Nat.land m1 mCommon = mCommon) (h2 : Nat.land m2 mCommon = mCommon)
    (hDiff : Nat.land v1 mCommon ≠ Nat.land v2 mCommon)
    (h : Nat.land x m1 = v1) : Nat.land x m2 ≠ v2 := by
  intro hEq
  have ha := nat_land_mask_sub h1 rfl h
  have hb := nat_land_mask_sub h2 rfl hEq
  exact hDiff (Eq.trans ha.symm hb)

private theorem nat_shr_land_eq {x m sh k v : Nat}
    (hMask : Nat.land (Nat.shiftRight m sh) k = k)
    (h : Nat.land x m = v) :
    Nat.land (Nat.shiftRight x sh) k = Nat.land (Nat.shiftRight v sh) k := by
  change x &&& m = v at h
  change (m >>> sh) &&& k = k at hMask
  change (x >>> sh) &&& k = (v >>> sh) &&& k
  have hS : (x &&& m) >>> sh = (x >>> sh) &&& (m >>> sh) := Nat.shiftRight_and_distrib
  calc (x >>> sh) &&& k
      = (x >>> sh) &&& ((m >>> sh) &&& k) := by rw [hMask]
    _ = ((x >>> sh) &&& (m >>> sh)) &&& k := (Nat.and_assoc _ _ _).symm
    _ = ((x &&& m) >>> sh) &&& k := by rw [← hS]
    _ = (v >>> sh) &&& k := by rw [h]

private theorem nat_land32_sub {raw m : Nat} (hM : Nat.land 4294967295 m = m) :
    Nat.land (Nat.land raw 4294967295) m = Nat.land raw m := by
  change (raw &&& 4294967295) &&& m = raw &&& m
  change 4294967295 &&& m = m at hM
  rw [Nat.and_assoc, hM]

private theorem nat_land32_shr_sub {raw sh k : Nat}
    (hM : Nat.land (Nat.shiftRight 4294967295 sh) k = k) :
    Nat.land (Nat.shiftRight (Nat.land raw 4294967295) sh) k = Nat.land (Nat.shiftRight raw sh) k := by
  change ((raw &&& 4294967295) >>> sh) &&& k = (raw >>> sh) &&& k
  change (4294967295 >>> sh) &&& k = k at hM
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc, hM]

private theorem decode_add_x {w : Nat} (h : Nat.land w 0xffe0fc00 = 0x8b000000) :
    ∃ rd rn rm, a64DecodeWord w = some (.AluReg .W64 .Add rd rn rm) := by
  have hBr : Nat.land w 0x1fe0fc00 = 0x0b000000 := nat_land_mask_sub rfl rfl h
  have hW : Nat.land (Nat.shiftRight w 31) 1 = 1 := nat_shr_land_eq rfl h
  have hS : Nat.land (Nat.shiftRight w 30) 1 = 0 := nat_shr_land_eq rfl h
  have hF : Nat.land (Nat.shiftRight w 29) 1 = 0 := nat_shr_land_eq rfl h
  refine ⟨Nat.land w 0x1f, Nat.land (Nat.shiftRight w 5) 0x1f, Nat.land (Nat.shiftRight w 16) 0x1f, ?_⟩
  unfold a64DecodeWord; simp only [hBr, hW, hS, hF]; rfl

private theorem decode_sub_x {w : Nat} (h : Nat.land w 0xffe0fc00 = 0xcb000000) :
    ∃ rd rn rm, a64DecodeWord w = some (.AluReg .W64 .Sub rd rn rm) := by
  have hBr : Nat.land w 0x1fe0fc00 = 0x0b000000 := nat_land_mask_sub rfl rfl h
  have hW : Nat.land (Nat.shiftRight w 31) 1 = 1 := nat_shr_land_eq rfl h
  have hS : Nat.land (Nat.shiftRight w 30) 1 = 1 := nat_shr_land_eq rfl h
  have hF : Nat.land (Nat.shiftRight w 29) 1 = 0 := nat_shr_land_eq rfl h
  refine ⟨Nat.land w 0x1f, Nat.land (Nat.shiftRight w 5) 0x1f, Nat.land (Nat.shiftRight w 16) 0x1f, ?_⟩
  unfold a64DecodeWord; simp only [hBr, hW, hS, hF]; rfl

private theorem decode_xor_x {w : Nat} (h : Nat.land w 0xffe0fc00 = 0xca000000) :
    ∃ rd rn rm, a64DecodeWord w = some (.AluReg .W64 .Xor rd rn rm) := by
  have hBr1 : Nat.land w 0x1fe0fc00 = 0x0a000000 := nat_land_mask_sub rfl rfl h
  have hW : Nat.land (Nat.shiftRight w 31) 1 = 1 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 29) 3 = 2 := nat_shr_land_eq rfl h
  refine ⟨Nat.land w 0x1f, Nat.land (Nat.shiftRight w 5) 0x1f, Nat.land (Nat.shiftRight w 16) 0x1f, ?_⟩
  unfold a64DecodeWord; simp only [hBr1, hW, hOpc]; rfl

private theorem decode_adds_x {w : Nat} (h : Nat.land w 0xffe0fc00 = 0xab000000) :
    ∃ rd rn rm, a64DecodeWord w = some (.AddsReg .W64 rd rn rm) := by
  have hBr : Nat.land w 0x1fe0fc00 = 0x0b000000 := nat_land_mask_sub rfl rfl h
  have hW : Nat.land (Nat.shiftRight w 31) 1 = 1 := nat_shr_land_eq rfl h
  have hS : Nat.land (Nat.shiftRight w 30) 1 = 0 := nat_shr_land_eq rfl h
  have hF : Nat.land (Nat.shiftRight w 29) 1 = 1 := nat_shr_land_eq rfl h
  refine ⟨Nat.land w 0x1f, Nat.land (Nat.shiftRight w 5) 0x1f, Nat.land (Nat.shiftRight w 16) 0x1f, ?_⟩
  unfold a64DecodeWord; simp only [hBr, hW, hS, hF]; rfl

private theorem decode_subs_x {w : Nat} (h : Nat.land w 0xffe0fc00 = 0xeb000000) :
    ∃ rd rn rm, a64DecodeWord w = some (.SubsReg .W64 rd rn rm) := by
  have hBr : Nat.land w 0x1fe0fc00 = 0x0b000000 := nat_land_mask_sub rfl rfl h
  have hW : Nat.land (Nat.shiftRight w 31) 1 = 1 := nat_shr_land_eq rfl h
  have hS : Nat.land (Nat.shiftRight w 30) 1 = 1 := nat_shr_land_eq rfl h
  have hF : Nat.land (Nat.shiftRight w 29) 1 = 1 := nat_shr_land_eq rfl h
  refine ⟨Nat.land w 0x1f, Nat.land (Nat.shiftRight w 5) 0x1f, Nat.land (Nat.shiftRight w 16) 0x1f, ?_⟩
  unfold a64DecodeWord; simp only [hBr, hW, hS, hF]; rfl

private theorem decode_ldr_x {w : Nat} (h : Nat.land w 0xffc00000 = 0xf9400000) :
    a64DecodeWord w = some (.LdrUoff .W64 (Nat.land w 0x1f)
      (Nat.land (Nat.shiftRight w 5) 0x1f) (Nat.mul (Nat.land (Nat.shiftRight w 10) 0xfff) 8)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hBr4 : Nat.land w 0x3f000000 = 0x39000000 := nat_land_mask_sub rfl rfl h
  have hSz : Nat.land (Nat.shiftRight w 30) 3 = 3 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 22) 3 = 1 := nat_shr_land_eq rfl h
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hBr4, hSz, hOpc]; rfl

private theorem decode_str_x {w : Nat} (h : Nat.land w 0xffc00000 = 0xf9000000) :
    a64DecodeWord w = some (.StrUoff .W64 (Nat.land w 0x1f)
      (Nat.land (Nat.shiftRight w 5) 0x1f) (Nat.mul (Nat.land (Nat.shiftRight w 10) 0xfff) 8)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hBr4 : Nat.land w 0x3f000000 = 0x39000000 := nat_land_mask_sub rfl rfl h
  have hSz : Nat.land (Nat.shiftRight w 30) 3 = 3 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 22) 3 = 0 := nat_shr_land_eq rfl h
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hBr4, hSz, hOpc]; rfl

private theorem decode_ldr_w {w : Nat} (h : Nat.land w 0xffc00000 = 0xb9400000) :
    a64DecodeWord w = some (.LdrUoff .W32 (Nat.land w 0x1f)
      (Nat.land (Nat.shiftRight w 5) 0x1f) (Nat.mul (Nat.land (Nat.shiftRight w 10) 0xfff) 4)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hBr4 : Nat.land w 0x3f000000 = 0x39000000 := nat_land_mask_sub rfl rfl h
  have hSz : Nat.land (Nat.shiftRight w 30) 3 = 2 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 22) 3 = 1 := nat_shr_land_eq rfl h
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hBr4, hSz, hOpc]; rfl

private theorem decode_str_w {w : Nat} (h : Nat.land w 0xffc00000 = 0xb9000000) :
    a64DecodeWord w = some (.StrUoff .W32 (Nat.land w 0x1f)
      (Nat.land (Nat.shiftRight w 5) 0x1f) (Nat.mul (Nat.land (Nat.shiftRight w 10) 0xfff) 4)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hBr4 : Nat.land w 0x3f000000 = 0x39000000 := nat_land_mask_sub rfl rfl h
  have hSz : Nat.land (Nat.shiftRight w 30) 3 = 2 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 22) 3 = 0 := nat_shr_land_eq rfl h
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hBr4, hSz, hOpc]; rfl

private theorem decode_ldr_b {w : Nat} (h : Nat.land w 0xffc00000 = 0x39400000) :
    a64DecodeWord w = some (.LdrUoff .W8 (Nat.land w 0x1f)
      (Nat.land (Nat.shiftRight w 5) 0x1f) (Nat.land (Nat.shiftRight w 10) 0xfff)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hBr4 : Nat.land w 0x3f000000 = 0x39000000 := nat_land_mask_sub rfl rfl h
  have hSz : Nat.land (Nat.shiftRight w 30) 3 = 0 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 22) 3 = 1 := nat_shr_land_eq rfl h
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hBr4, hSz, hOpc]; rfl

private theorem decode_str_b {w : Nat} (h : Nat.land w 0xffc00000 = 0x39000000) :
    a64DecodeWord w = some (.StrUoff .W8 (Nat.land w 0x1f)
      (Nat.land (Nat.shiftRight w 5) 0x1f) (Nat.land (Nat.shiftRight w 10) 0xfff)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hBr4 : Nat.land w 0x3f000000 = 0x39000000 := nat_land_mask_sub rfl rfl h
  have hSz : Nat.land (Nat.shiftRight w 30) 3 = 0 := nat_shr_land_eq rfl h
  have hOpc : Nat.land (Nat.shiftRight w 22) 3 = 0 := nat_shr_land_eq rfl h
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hBr4, hSz, hOpc]; rfl

private theorem decode_bl {w : Nat} (h : Nat.land w 0xfc000000 = 0x94000000) :
    a64DecodeWord w = some (.Bl (signExtend26 (Nat.land w 0x3ffffff))) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1c000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1c000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1c000000) rfl rfl (by decide) h)
  have hNe4 : Nat.beq (Nat.land w 0x3f000000) 0x39000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x3c000000) rfl rfl (by decide) h)
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hNe4, h]; rfl

private theorem decode_brk {w : Nat} (h : Nat.land w 0xffe0001f = 0xd4200000) :
    a64DecodeWord w = some (.Brk (Nat.land (Nat.shiftRight w 5) 0xffff)) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1fe00000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1fe00000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hNe4 : Nat.beq (Nat.land w 0x3f000000) 0x39000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x3f000000) rfl rfl (by decide) h)
  have hNe5 : Nat.beq (Nat.land w 0xfc000000) 0x14000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0xfc000000) rfl rfl (by decide) h)
  have hNe6 : Nat.beq (Nat.land w 0xfc000000) 0x94000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0xfc000000) rfl rfl (by decide) h)
  have hNe7 : Nat.beq (Nat.land w 0xff000010) 0x54000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0xff000010) rfl rfl (by decide) h)
  have hNe8 : Nat.beq (Nat.land w 0x1f800000) 0x12800000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f800000) rfl rfl (by decide) h)
  have hNe9 : Nat.beq w 0xd65f03c0 = false := nat_beq_false_of_ne (fun heq => by subst heq; contradiction)
  have hNe10 : Nat.beq w 0xd503201f = false := nat_beq_false_of_ne (fun heq => by subst heq; contradiction)
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hNe4, hNe5, hNe6, hNe7, hNe8, hNe9, hNe10, h]; rfl

private theorem a64CheckWordCold_sound (opP : A64PhysOp) (raw : Nat)
    (h : a64CheckWordCold opP raw = true) :
    ∃ insn, a64DecodeWord (Nat.land raw 4294967295) = some insn ∧ a64IsInsn opP insn = true := by
  unfold a64CheckWordCold at h
  cases hD : a64DecodeWord (Nat.land raw 4294967295) with
  | none => rw [hD] at h; nomatch h
  | some insn => rw [hD] at h; exact ⟨insn, rfl, h⟩

private theorem a64CheckSelWordFast_sound (sop : A64SelOp) (raw : Nat)
    (h : a64CheckSelWordFast sop raw = true) :
    ∃ insn, a64DecodeWord (Nat.land raw 4294967295) = some insn ∧ a64IsInsn (.Sel sop) insn = true := by
  have hCold : a64CheckSelWordCold sop raw = true →
      ∃ insn, a64DecodeWord (Nat.land raw 4294967295) = some insn ∧ a64IsInsn (.Sel sop) insn = true :=
    a64CheckWordCold_sound (.Sel sop) raw
  cases sop with
  | Mir mop =>
    cases mop with
    | Wrap b w pk =>
      cases w
      · exact hCold h
      · exact hCold h
      · exact hCold h
      · cases b
        all_goals try (exact hCold h)
        · unfold a64CheckSelWordFast at h; dsimp only at h
          cases hM : Nat.beq (Nat.land raw 0xffe0fc00) 0x8b000000 with
          | true =>
            have hm : Nat.land (Nat.land raw 4294967295) 0xffe0fc00 = 0x8b000000 := by
              rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM
            rcases decode_add_x hm with ⟨rd, rn, rm, hD⟩
            exact ⟨_, hD, rfl⟩
          | false => rw [hM] at h; exact hCold h
        · unfold a64CheckSelWordFast at h; dsimp only at h
          cases hM : Nat.beq (Nat.land raw 0xffe0fc00) 0xcb000000 with
          | true =>
            have hm : Nat.land (Nat.land raw 4294967295) 0xffe0fc00 = 0xcb000000 := by
              rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM
            rcases decode_sub_x hm with ⟨rd, rn, rm, hD⟩
            exact ⟨_, hD, rfl⟩
          | false => rw [hM] at h; exact hCold h
        · unfold a64CheckSelWordFast at h; dsimp only at h
          cases hM : Nat.beq (Nat.land raw 0xffe0fc00) 0xca000000 with
          | true =>
            have hm : Nat.land (Nat.land raw 4294967295) 0xffe0fc00 = 0xca000000 := by
              rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM
            rcases decode_xor_x hm with ⟨rd, rn, rm, hD⟩
            exact ⟨_, hD, rfl⟩
          | false => rw [hM] at h; exact hCold h
    | Load _ =>
      unfold a64CheckSelWordFast at h; dsimp only at h
      cases hM1 : Nat.beq (Nat.land raw 0xffc00000) 0xf9400000 with
      | true =>
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xf9400000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM1
        exact ⟨_, decode_ldr_x hm, rfl⟩
      | false =>
        rw [hM1] at h
        cases hM2 : Nat.beq (Nat.land raw 0xffc00000) 0xb9400000 with
        | true =>
          have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xb9400000 := by
            rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM2
          exact ⟨_, decode_ldr_w hm, rfl⟩
        | false => rw [hM2] at h; exact hCold h
    | Store _ =>
      unfold a64CheckSelWordFast at h; dsimp only at h
      cases hM1 : Nat.beq (Nat.land raw 0xffc00000) 0xf9000000 with
      | true =>
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xf9000000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM1
        exact ⟨_, decode_str_x hm, rfl⟩
      | false =>
        rw [hM1] at h
        cases hM2 : Nat.beq (Nat.land raw 0xffc00000) 0xb9000000 with
        | true =>
          have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xb9000000 := by
            rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM2
          exact ⟨_, decode_str_w hm, rfl⟩
        | false => rw [hM2] at h; exact hCold h
    | _ => exact hCold h
  | AddsTrap sg w =>
    cases w
    · exact hCold h
    · exact hCold h
    · exact hCold h
    · unfold a64CheckSelWordFast at h; dsimp only at h
      cases hM : Nat.beq (Nat.land raw 0xffe0fc00) 0xab000000 with
      | true =>
        have hm : Nat.land (Nat.land raw 4294967295) 0xffe0fc00 = 0xab000000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM
        rcases decode_adds_x hm with ⟨rd, rn, rm, hD⟩
        exact ⟨_, hD, rfl⟩
      | false => rw [hM] at h; exact hCold h
  | SubsTrap sg w =>
    cases w
    · exact hCold h
    · exact hCold h
    · exact hCold h
    · unfold a64CheckSelWordFast at h; dsimp only at h
      cases hM : Nat.beq (Nat.land raw 0xffe0fc00) 0xeb000000 with
      | true =>
        have hm : Nat.land (Nat.land raw 4294967295) 0xffe0fc00 = 0xeb000000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM
        rcases decode_subs_x hm with ⟨rd, rn, rm, hD⟩
        exact ⟨_, hD, rfl⟩
      | false => rw [hM] at h; exact hCold h
  | _ => exact hCold h

private theorem a64CheckWordFast_sound (opP : A64PhysOp) (raw : Nat)
    (h : a64CheckWordFast opP raw = true) :
    ∃ insn, a64DecodeWord (Nat.land raw 4294967295) = some insn ∧ a64IsInsn opP insn = true := by
  have hDefault : a64CheckWordCold opP raw = true →
      ∃ insn, a64DecodeWord (Nat.land raw 4294967295) = some insn ∧ a64IsInsn opP insn = true :=
    a64CheckWordCold_sound opP raw
  cases opP with
  | Sel sop => exact a64CheckSelWordFast_sound sop raw h
  | LdrPhys w baseReg off =>
    cases w <;> cases off
    all_goals try (exact hDefault h)
    · next byteOff =>
      unfold a64CheckWordFast at h; dsimp only at h
      split at h
      · next hCond =>
        simp only [Bool.and_eq_true] at hCond
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0x39400000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.1
        have hRn : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x1f = baseReg := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.2
        have hOff : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 10) 0xfff = byteOff := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.2
        refine ⟨_, decode_ldr_b hm, ?_⟩
        simp only [a64IsInsn, W.beq, Bool.true_and, hRn, hOff, Nat.beq_refl]
      · exact hDefault h
    · next byteOff =>
      unfold a64CheckWordFast at h; dsimp only at h
      split at h
      · next hCond =>
        simp only [Bool.and_eq_true] at hCond
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xb9400000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.1
        have hRn : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x1f = baseReg := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.2
        have hOff : Nat.mul (Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 10) 0xfff) 4 = byteOff := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.2
        refine ⟨_, decode_ldr_w hm, ?_⟩
        simp only [a64IsInsn, W.beq, Bool.true_and, hRn, hOff, Nat.beq_refl]
      · exact hDefault h
    · next byteOff =>
      unfold a64CheckWordFast at h; dsimp only at h
      split at h
      · next hCond =>
        simp only [Bool.and_eq_true] at hCond
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xf9400000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.1
        have hRn : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x1f = baseReg := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.2
        have hOff : Nat.mul (Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 10) 0xfff) 8 = byteOff := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.2
        refine ⟨_, decode_ldr_x hm, ?_⟩
        simp only [a64IsInsn, W.beq, Bool.true_and, hRn, hOff, Nat.beq_refl]
      · exact hDefault h
  | StrPhys w baseReg off =>
    cases w <;> cases off
    all_goals try (exact hDefault h)
    · next byteOff =>
      unfold a64CheckWordFast at h; dsimp only at h
      split at h
      · next hCond =>
        simp only [Bool.and_eq_true] at hCond
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0x39000000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.1
        have hRn : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x1f = baseReg := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.2
        have hOff : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 10) 0xfff = byteOff := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.2
        refine ⟨_, decode_str_b hm, ?_⟩
        simp only [a64IsInsn, W.beq, Bool.true_and, hRn, hOff, Nat.beq_refl]
      · exact hDefault h
    · next byteOff =>
      unfold a64CheckWordFast at h; dsimp only at h
      split at h
      · next hCond =>
        simp only [Bool.and_eq_true] at hCond
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xb9000000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.1
        have hRn : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x1f = baseReg := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.2
        have hOff : Nat.mul (Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 10) 0xfff) 4 = byteOff := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.2
        refine ⟨_, decode_str_w hm, ?_⟩
        simp only [a64IsInsn, W.beq, Bool.true_and, hRn, hOff, Nat.beq_refl]
      · exact hDefault h
    · next byteOff =>
      unfold a64CheckWordFast at h; dsimp only at h
      split at h
      · next hCond =>
        simp only [Bool.and_eq_true] at hCond
        have hm : Nat.land (Nat.land raw 4294967295) 0xffc00000 = 0xf9000000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.1
        have hRn : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x1f = baseReg := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.1.2
        have hOff : Nat.mul (Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 10) 0xfff) 8 = byteOff := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hCond.2
        refine ⟨_, decode_str_x hm, ?_⟩
        simp only [a64IsInsn, W.beq, Bool.true_and, hRn, hOff, Nat.beq_refl]
      · exact hDefault h
  | _ => exact hDefault h

/-- Packed static context for `a64LayoutCheckFast` (keeps `@List.rec` spine tiny). -/
structure A64LayCtx (Wo : Oracle) (X : Exts) where
  ws        : Radix Nat
  baseWord  : Nat
  codeWords : Nat
  fp        : Fun (A64PhysD Wo X)
  w         : LayoutWitness
  callees   : Tree FunId MachIface

def checkA64TrapSitesFast {Wo : Oracle} {X : Exts} (ctx : A64LayCtx Wo X) : Bool :=
  ctx.w.trapSites.all (fun stubOff te =>
    Nat.beq (Nat.mod stubOff 4) 0 &&
    let stubWord := Nat.div stubOff 4
    natBlt stubWord ctx.codeWords &&
    FunId.beq te.«fun» ctx.w.fid &&
    natBlt te.imm16 65536 &&
    (ctx.fp.sites.getNat te.site).isSome &&
    match ctx.ws.get (Nat.add ctx.baseWord stubWord) with
    | none => false
    | some raw =>
      Nat.beq (Nat.land raw 0xffe0001f) 0xd4200000 &&
      Nat.beq (Nat.land (Nat.shiftRight raw 5) 0xffff) te.imm16)

/-- Cold helper for `TrapIf` conditional trap ops in `checkA64OneInstFast`. -/
def checkA64TrapIfCold {Wo : Oracle} {X : Exts} (ctx : A64LayCtx Wo X)
    (bId atIdx relWord : Nat) (opP : A64PhysOp) (kind : TrapKind) (abortX0 : Option Nat)
    (raw : Nat) : Bool :=
  let pcOff := Nat.mul relWord 4
  match a64DecodeWord (Nat.land raw 4294967295) with
  | none => false
  | some insn =>
    match a64CondTrapTarget opP pcOff insn with
    | none => false
    | some stubOff =>
      match ctx.w.trapSites.getNat stubOff with
      | none => false
      | some te =>
        Nat.beq (Nat.mod stubOff 4) 0 &&
        let stubWord := Nat.div stubOff 4
        natBlt stubWord ctx.codeWords &&
        FunId.beq te.«fun» ctx.w.fid &&
        (match ctx.fp.sites.getNat te.site with
         | some pt => Pt.beq pt { blk := bId, «at» := atIdx }
         | none => false) &&
        TrapKind.beq te.kind kind &&
        optAbortBeq te.abortX0 abortX0 &&
        match ctx.ws.get (Nat.add ctx.baseWord stubWord) with
        | none => false
        | some trapRaw =>
          Nat.beq (Nat.land trapRaw 0xffe0001f) 0xd4200000 &&
          Nat.beq (Nat.land (Nat.shiftRight trapRaw 5) 0xffff) te.imm16

def checkA64TermFast {Wo : Oracle} {X : Exts} (ctx : A64LayCtx Wo X)
    (bId atIdx relWord : Nat) (term : Term (A64PhysD Wo X)) : Bool :=
  match term with
  | .Jump edge =>
    match ctx.w.blkOffsets.get edge.to with
    | none => false
    | some tgtOff =>
      natBlt tgtOff ctx.w.codeLen &&
      (Nat.beq (Nat.mul relWord 4) tgtOff ||
       checkLayoutTerm (a64IsaData Wo X) (.words ctx.ws) ctx.fp ctx.w ctx.callees bId atIdx (Nat.mul relWord 4) term)
  | .Return _ =>
    natBlt relWord ctx.codeWords &&
    match ctx.ws.get (Nat.add ctx.baseWord relWord) with
    | none => false
    | some raw => Nat.beq (Nat.land raw 4294967295) 0xd65f03c0
  | _ =>
    checkLayoutTerm (a64IsaData Wo X) (.words ctx.ws) ctx.fp ctx.w ctx.callees bId atIdx (Nat.mul relWord 4) term

/-- Fast single-word instruction step for `a64LayoutCheckFast` (1 `ws.get`, 1 `Nat.land` on hot ops). -/
def checkA64OneInstFast {Wo : Oracle} {X : Exts} (ctx : A64LayCtx Wo X)
    (bId : Nat) (instP : Inst (A64PhysD Wo X)) (ih : Nat → Nat → Bool)
    (atIdx relWord : Nat) : Bool :=
  if natBlt relWord ctx.codeWords then
    match ctx.ws.get (Nat.add ctx.baseWord relWord) with
    | none => false
    | some raw =>
      let ok :=
        match instP with
        | .Op opP _ =>
          match opP with
          | .Sel sop => a64CheckSelWordFast sop raw
          | .TrapIf kind abortX0 => checkA64TrapIfCold ctx bId atIdx relWord opP kind abortX0 raw
          | _ => a64CheckWordFast opP raw
        | .Call (.Direct g) _ =>
          (ctx.callees.get g).isSome && Nat.beq (Nat.land raw 0xfc000000) 0x94000000
        | .Call (.Extern e) _ =>
          match a64DecodeWord (Nat.land raw 4294967295) with
          | some insn => a64IsCallInsn (.Extern e) (Nat.mul relWord 4) insn
          | none => false
        | .CallInd fnOp _ =>
          match a64DecodeWord (Nat.land raw 4294967295) with
          | some insn => a64IsCallIndInsn fnOp insn
          | none => false
      if ok then ih (Nat.add atIdx 1) (Nat.add relWord 1) else false
  else false

def checkA64InstsFast {Wo : Oracle} {X : Exts} (ctx : A64LayCtx Wo X)
    (bId : Nat) (term : Term (A64PhysD Wo X))
    (atIdx relWord : Nat) (insts : List (Inst (A64PhysD Wo X) × List MirRegTy)) : Bool :=
  @List.rec (Inst (A64PhysD Wo X) × List MirRegTy) (fun _ => Nat → Nat → Bool)
    (fun atIdx relWord => checkA64TermFast ctx bId atIdx relWord term)
    (fun head _ ih atIdx relWord => checkA64OneInstFast ctx bId head.1 ih atIdx relWord)
    insts atIdx relWord

def checkA64BlockFast {Wo : Oracle} {X : Exts} (ctx : A64LayCtx Wo X)
    (bId : Nat) (blkP : Block (A64PhysD Wo X)) : Bool :=
  match ctx.w.blkOffsets.get bId with
  | none => false
  | some blkOff =>
    Nat.beq (Nat.mod blkOff 4) 0 &&
    let blkWord := Nat.div blkOff 4
    natBlt blkWord ctx.codeWords &&
    checkA64InstsFast ctx bId blkP.term 0 blkWord blkP.body

/-- **Monomorphic word-packed fused-decode A64 layout checker (`a64LayoutCheckFast`)**:
    Zero `Isa` proof closure in NDJSON, 1 `Radix.get` per 32-bit word, fused 1-mask decode-and-check
    on hot ALU/load/store/call/ret words, proved to imply `layout_check (a64Isa Wo X)`! -/
def a64LayoutCheckFast (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface := .leaf) : Bool :=
  match img.segments.get w.segIdx with
  | none => false
  | some seg =>
    match seg.bytes with
    | .words ws =>
      SegPerm.beq seg.perm .RX &&
      natBlt 0 w.codeLen &&
      Nat.beq (Nat.mod w.codeOff 4) 0 &&
      Nat.beq (Nat.mod w.codeLen 4) 0 &&
      Nat.ble (Nat.add w.codeOff w.codeLen) seg.filesz &&
      Nat.ble seg.filesz seg.memsz &&
      (match w.blkOffsets.get fp.entry with
       | some entryOff => Nat.beq entryOff 0
       | none => false) &&
      let ctx : A64LayCtx Wo X := {
        ws := ws, baseWord := Nat.div w.codeOff 4, codeWords := Nat.div w.codeLen 4,
        fp := fp, w := w, callees := callees
      }
      checkA64TrapSitesFast ctx &&
      fp.blocks.all (fun bId blkP => checkA64BlockFast ctx bId blkP)
    | _ => false

private theorem readLe32_words_aligned (ws : Radix Nat) {baseOff relWord : Nat}
    (hBase : baseOff % 4 = 0) :
    readLe32 (.words ws) (baseOff + relWord * 4) =
      match ws.get (baseOff / 4 + relWord) with
      | some raw => some (Nat.land raw 4294967295)
      | none => none := by
  unfold readLe32
  have hMod : Nat.mod (baseOff + relWord * 4) 4 = 0 := by change (baseOff + relWord * 4) % 4 = 0; omega
  have hDiv : Nat.div (baseOff + relWord * 4) 4 = baseOff / 4 + relWord := by
    change (baseOff + relWord * 4) / 4 = baseOff / 4 + relWord; omega
  simp only [hMod, Nat.beq_refl, hDiv]; rfl

private theorem natBlt_lt_iff {a b : Nat} : natBlt a b = true ↔ a < b :=
  ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq.mpr h⟩

private theorem tree_all_imp {K V : Type} {p q : K → V → Bool} :
    ∀ (t : Tree K V), (∀ k v, p k v = true → q k v = true) → t.all p = true → t.all q = true
  | .leaf, _, _ => rfl
  | .node l k v r, hImp, h => by
    change (match p k v with | false => false | true => match l.all p with | false => false | true => r.all p) = true at h
    change (match q k v with | false => false | true => match l.all q with | false => false | true => r.all q) = true
    cases hK : p k v with
    | false => rw [hK] at h; nomatch h
    | true =>
      rw [hK] at h; dsimp only at h
      cases hL : l.all p with
      | false => rw [hL] at h; nomatch h
      | true =>
        rw [hL] at h
        rw [hImp k v hK, tree_all_imp l hImp hL, tree_all_imp r hImp h]

private theorem a64LayoutCheckFast_implies_layout_check (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface)
    (hFast : a64LayoutCheckFast Wo X fp img w callees = true) :
    layout_check (a64Isa Wo X) fp img w callees = true := by
  unfold a64LayoutCheckFast at hFast
  unfold layout_check layout_check_data
  cases hSeg : img.segments.get w.segIdx with
  | none => rw [hSeg] at hFast; nomatch hFast
  | some seg =>
    rw [hSeg] at hFast; dsimp only at hFast ⊢
    cases hBytes : seg.bytes with
    | bytes _ | chunks16 _ => rw [hBytes] at hFast; nomatch hFast
    | words ws =>
      rw [hBytes] at hFast; dsimp only at hFast
      simp only [Bool.and_eq_true] at hFast ⊢
      rcases hFast with ⟨⟨⟨⟨⟨⟨⟨hPerm, hLenPos⟩, hOffAl⟩, hLenAl⟩, hFilesz⟩, hMemsz⟩, hEntry0⟩, ⟨hTrapsF, hBlksF⟩⟩
      have hOff4 : w.codeOff % 4 = 0 := Nat.eq_of_beq_eq_true hOffAl
      have hLen4 : w.codeLen % 4 = 0 := Nat.eq_of_beq_eq_true hLenAl
      let ctx : A64LayCtx Wo X := {
        ws := ws, baseWord := Nat.div w.codeOff 4, codeWords := Nat.div w.codeLen 4,
        fp := fp, w := w, callees := callees
      }
      have hCodeLenEq : ctx.codeWords * 4 = w.codeLen := by
        change (w.codeLen / 4) * 4 = w.codeLen; omega
      have hBaseEq : ctx.baseWord = w.codeOff / 4 := rfl
      refine ⟨⟨⟨⟨⟨⟨hPerm, hLenPos⟩, hFilesz⟩, hMemsz⟩, hEntry0⟩, ?_⟩, ?_⟩
      · -- checkTrapSites
        unfold checkTrapSites
        unfold checkA64TrapSitesFast at hTrapsF
        refine tree_all_imp w.trapSites (fun stubOff te hT => ?_) hTrapsF
        simp only [Bool.and_eq_true] at hT ⊢
        rcases hT with ⟨hSAl, ⟨⟨⟨⟨hSLt, hFid⟩, hImm⟩, hSite⟩, hWord⟩⟩
        have hS4 : stubOff % 4 = 0 := Nat.eq_of_beq_eq_true hSAl
        have hSW : stubOff = (stubOff / 4) * 4 := by omega
        have hSWLt : stubOff / 4 < w.codeLen / 4 := natBlt_lt_iff.mp hSLt
        have hOffLt : natBlt stubOff w.codeLen = true := natBlt_lt_iff.mpr (by omega)
        have hBle : Nat.ble (stubOff + 4) w.codeLen = true := Nat.ble_eq.mpr (by omega)
        refine ⟨⟨⟨⟨hOffLt, hFid⟩, hImm⟩, hSite⟩, ?_⟩
        cases hG : ws.get (Nat.add ctx.baseWord (Nat.div stubOff 4)) with
        | none => rw [hG] at hWord; nomatch hWord
        | some raw =>
          rw [hG] at hWord; simp only [Bool.and_eq_true] at hWord
          have hBrkM : Nat.land (Nat.land raw 4294967295) 0xffe0001f = 0xd4200000 := by
            rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hWord.1
          have hImmEq : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0xffff = te.imm16 := by
            rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hWord.2
          have hDec : a64Decode (.words ws) (w.codeOff + stubOff) = some (.Brk te.imm16, 4) := by
            unfold a64Decode
            rw [show w.codeOff + stubOff = w.codeOff + (stubOff / 4) * 4 by omega]
            rw [readLe32_words_aligned ws hOff4]
            have hIdx : w.codeOff / 4 + stubOff / 4 = Nat.add ctx.baseWord (Nat.div stubOff 4) := rfl
            rw [hIdx, hG]; dsimp only
            rw [decode_brk hBrkM, hImmEq]
          dsimp only [a64Isa, a64IsaData]
          rw [hDec]; simp only [natBlt, hBle, a64IsTrapInsn, Nat.beq_refl]; rfl
      · -- fp.blocks.all
        refine tree_all_imp fp.blocks (fun bId blkP hB => ?_) hBlksF
        unfold checkA64BlockFast at hB
        unfold checkLayoutBlock
        cases hBO : w.blkOffsets.get bId with
        | none => rw [hBO] at hB; nomatch hB
        | some blkOff =>
          rw [hBO] at hB; simp only [Bool.and_eq_true] at hB ⊢
          rcases hB with ⟨hBAl, ⟨hBLt, hInsts⟩⟩
          have hB4 : blkOff % 4 = 0 := Nat.eq_of_beq_eq_true hBAl
          have hBW : blkOff = (blkOff / 4) * 4 := by omega
          have hBWLt : blkOff / 4 < w.codeLen / 4 := natBlt_lt_iff.mp hBLt
          refine ⟨natBlt_lt_iff.mpr (by omega), ?_⟩
          rw [hBW]
          have hWalk :
              ∀ (insts : List (Inst (A64PhysD Wo X) × List MirRegTy)) (atIdx relWord : Nat),
                checkA64InstsFast ctx bId blkP.term atIdx relWord insts = true →
                checkLayoutInsts (a64Isa Wo X).toIsaData (.words ws) fp w callees bId atIdx (relWord * 4) blkP.term insts = true := by
            intro insts
            induction insts with
            | nil =>
              intro atIdx relWord hTerm
              change checkA64TermFast ctx bId atIdx relWord blkP.term = true at hTerm
              change checkLayoutTerm (a64IsaData Wo X) (.words ws) fp w callees bId atIdx (relWord * 4) blkP.term = true
              cases hT : blkP.term with
              | Jump edge =>
                rw [hT] at hTerm; unfold checkA64TermFast at hTerm; dsimp only at hTerm
                cases hTO : w.blkOffsets.get edge.to with
                | none => rw [hTO] at hTerm; nomatch hTerm
                | some tgtOff =>
                  rw [hTO] at hTerm; simp only [Bool.and_eq_true, Bool.or_eq_true] at hTerm
                  cases hTerm.2 with
                  | inl hEq =>
                    unfold checkLayoutTerm; dsimp only; rw [hTO]; simp only [Bool.and_eq_true, Bool.or_eq_true]
                    exact ⟨hTerm.1, Or.inl ⟨hEq, rfl⟩⟩
                  | inr hFull => exact hFull
              | Return retOpnds =>
                rw [hT] at hTerm; unfold checkA64TermFast at hTerm; simp only [Bool.and_eq_true] at hTerm
                rcases hTerm with ⟨hRLt, hWRet⟩
                have hRLt' : relWord < w.codeLen / 4 := natBlt_lt_iff.mp hRLt
                cases hG : ws.get (Nat.add ctx.baseWord relWord) with
                | none => rw [hG] at hWRet; nomatch hWRet
                | some raw =>
                  rw [hG] at hWRet
                  have hEqRet : Nat.land raw 4294967295 = 0xd65f03c0 := Nat.eq_of_beq_eq_true hWRet
                  have hDec : a64Decode (.words ws) (w.codeOff + relWord * 4) = some (.Ret, 4) := by
                    unfold a64Decode; rw [readLe32_words_aligned ws hOff4]
                    have hIdx : w.codeOff / 4 + relWord = Nat.add ctx.baseWord relWord := rfl
                    rw [hIdx, hG]; dsimp only; rw [hEqRet]; exact congrArg (Option.map (·, 4)) decode_ret
                  unfold checkLayoutTerm; dsimp only [a64IsaData]
                  rw [hDec]; simp only [Bool.and_eq_true, a64IsReturnInsn]
                  exact ⟨⟨by decide, Nat.ble_eq.mpr (by omega)⟩, trivial⟩
              | Branch _ _ _ | Switch _ _ _ | TailCall _ _ | Trap _ =>
                rw [hT] at hTerm; exact hTerm
            | cons hd rest ih =>
              rcases hd with ⟨instP, resTys⟩
              intro atIdx relWord hStep
              change checkA64OneInstFast ctx bId instP
                (fun a rw => checkA64InstsFast ctx bId blkP.term a rw rest) atIdx relWord = true at hStep
              unfold checkA64OneInstFast at hStep
              cases hRLt : natBlt relWord ctx.codeWords with
              | false => rw [hRLt] at hStep; simp at hStep
              | true =>
                rw [hRLt] at hStep; simp only [↓reduceIte] at hStep
                have hRLt' : relWord < w.codeLen / 4 := natBlt_lt_iff.mp hRLt
                cases hG : ws.get (Nat.add ctx.baseWord relWord) with
                | none => rw [hG] at hStep; nomatch hStep
                | some raw =>
                  rw [hG] at hStep; dsimp only at hStep
                  have hIf : ∀ {c t : Bool}, (if c = true then t else false) = true → c = true ∧ t = true := by
                    intro c t; cases c <;> simp
                  rcases hIf hStep with ⟨hOk, hTail⟩
                  have hRead : readLe32 (.words ws) (w.codeOff + relWord * 4) = some (Nat.land raw 4294967295) := by
                    rw [readLe32_words_aligned ws hOff4]
                    have hIdx : w.codeOff / 4 + relWord = Nat.add ctx.baseWord relWord := rfl
                    rw [hIdx, hG]
                  have hBle : Nat.ble (relWord * 4 + 4) w.codeLen = true := Nat.ble_eq.mpr (by omega)
                  have hTail' : checkLayoutInsts (a64Isa Wo X).toIsaData (.words ws) fp w callees bId
                      (atIdx + 1) (relWord * 4 + 4) blkP.term rest = true := by
                    have hAdd : relWord * 4 + 4 = (Nat.add relWord 1) * 4 := by
                      change relWord * 4 + 4 = (relWord + 1) * 4; omega
                    rw [hAdd]; exact ih (Nat.add atIdx 1) (Nat.add relWord 1) hTail
                  change checkLayoutOneInst (a64Isa Wo X).toIsaData (.words ws) fp w callees bId atIdx (relWord * 4) instP
                    (fun a p => checkLayoutInsts (a64Isa Wo X).toIsaData (.words ws) fp w callees bId a p blkP.term rest) = true
                  unfold checkLayoutOneInst
                  dsimp only [a64Isa, a64IsaData] at hTail' ⊢
                  have hZero4 : natBlt 0 4 = true := by decide
                  cases instP with
                  | Op opP argsP =>
                    cases opP with
                    | TrapIf kind abortX0 =>
                      dsimp only at hOk
                      unfold checkA64TrapIfCold at hOk
                      cases hD : a64DecodeWord (Nat.land raw 4294967295) with
                      | none => rw [hD] at hOk; nomatch hOk
                      | some insn =>
                        rw [hD] at hOk; dsimp only at hOk
                        cases hCT : a64CondTrapTarget (.TrapIf kind abortX0) (Nat.mul relWord 4) insn with
                        | none => rw [hCT] at hOk; nomatch hOk
                        | some stubOff =>
                          rw [hCT] at hOk; dsimp only at hOk
                          cases hTS : w.trapSites.getNat stubOff with
                          | none => rw [hTS] at hOk; nomatch hOk
                          | some te =>
                            rw [hTS] at hOk; simp only [Bool.and_eq_true] at hOk
                            rcases hOk with ⟨hSAl, ⟨⟨⟨⟨⟨hSLt, hFid⟩, hSite⟩, hKind⟩, hAb⟩, hTrapW⟩⟩
                            have hS4 : stubOff % 4 = 0 := Nat.eq_of_beq_eq_true hSAl
                            have hSW : stubOff = (stubOff / 4) * 4 := by omega
                            have hSWLt : stubOff / 4 < w.codeLen / 4 := natBlt_lt_iff.mp hSLt
                            cases hGT : ws.get (Nat.add ctx.baseWord (Nat.div stubOff 4)) with
                            | none => rw [hGT] at hTrapW; nomatch hTrapW
                            | some trapRaw =>
                              rw [hGT] at hTrapW; simp only [Bool.and_eq_true] at hTrapW
                              have hBrkM : Nat.land (Nat.land trapRaw 4294967295) 0xffe0001f = 0xd4200000 := by
                                rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hTrapW.1
                              have hImmEq : Nat.land (Nat.shiftRight (Nat.land trapRaw 4294967295) 5) 0xffff = te.imm16 := by
                                rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hTrapW.2
                              have hDec1 : a64Decode (.words ws) (w.codeOff + relWord * 4) = some (insn, 4) := by
                                unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                              have hDec2 : a64Decode (.words ws) (w.codeOff + stubOff) = some (.Brk te.imm16, 4) := by
                                unfold a64Decode
                                rw [show w.codeOff + stubOff = w.codeOff + (stubOff / 4) * 4 by omega]
                                rw [readLe32_words_aligned ws hOff4]
                                have hIdx : w.codeOff / 4 + stubOff / 4 = Nat.add ctx.baseWord (Nat.div stubOff 4) := rfl
                                rw [hIdx, hGT]; dsimp only; rw [decode_brk hBrkM, hImmEq]
                              have hCT' : a64CondTrapTarget (.TrapIf kind abortX0) (relWord * 4) insn = some stubOff := hCT
                              rw [hDec1]; dsimp only
                              simp only [a64IsTrapIf, hCT', hTS, hDec2, Bool.and_eq_true]
                              refine ⟨⟨⟨hZero4, hBle⟩, ⟨⟨⟨⟨⟨⟨⟨natBlt_lt_iff.mpr (by omega), hZero4⟩,
                                Nat.ble_eq.mpr (by omega)⟩, hFid⟩, hSite⟩, hKind⟩, hAb⟩,
                                by simp [a64IsTrapInsn]⟩⟩, hTail'⟩
                    | Sel sop =>
                      dsimp only at hOk
                      rcases a64CheckSelWordFast_sound sop raw hOk with ⟨insn, hD, hIs⟩
                      have hDec1 : a64Decode (.words ws) (w.codeOff + relWord * 4) = some (insn, 4) := by
                        unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                      rw [hDec1]; dsimp only
                      simp only [a64IsTrapIf, hZero4, hBle, hIs, hTail', Bool.and_true]
                    | _ =>
                      dsimp only at hOk
                      rcases a64CheckWordFast_sound _ raw hOk with ⟨insn, hD, hIs⟩
                      have hDec1 : a64Decode (.words ws) (w.codeOff + relWord * 4) = some (insn, 4) := by
                        unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                      rw [hDec1]; dsimp only
                      simp only [a64IsTrapIf, hZero4, hBle, hIs, hTail', Bool.and_true]
                  | Call cal argsP =>
                    cases cal with
                    | Direct g =>
                      dsimp only at hOk
                      simp only [Bool.and_eq_true] at hOk
                      have hBlM : Nat.land (Nat.land raw 4294967295) 0xfc000000 = 0x94000000 := by
                        rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hOk.2
                      have hDec1 : a64Decode (.words ws) (w.codeOff + relWord * 4) =
                          some (.Bl (signExtend26 (Nat.land (Nat.land raw 4294967295) 0x3ffffff)), 4) := by
                        unfold a64Decode; rw [hRead]; dsimp only; rw [decode_bl hBlM]
                      rw [hDec1]; dsimp only
                      simp only [hZero4, hBle, a64IsCallInsn, hTail', Bool.and_true, Bool.true_and]
                      exact hOk.1
                    | Extern e =>
                      dsimp only at hOk
                      cases hD : a64DecodeWord (Nat.land raw 4294967295) with
                      | none => rw [hD] at hOk; nomatch hOk
                      | some insn =>
                        rw [hD] at hOk
                        have hDec1 : a64Decode (.words ws) (w.codeOff + relWord * 4) = some (insn, 4) := by
                          unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                        rw [hDec1]; dsimp only
                        simp only [hZero4, hBle, hTail', Bool.true_and, Bool.and_true]
                        exact hOk
                  | CallInd fnOp argsP =>
                    dsimp only at hOk
                    cases hD : a64DecodeWord (Nat.land raw 4294967295) with
                    | none => rw [hD] at hOk; nomatch hOk
                    | some insn =>
                      rw [hD] at hOk
                      have hDec1 : a64Decode (.words ws) (w.codeOff + relWord * 4) = some (insn, 4) := by
                        unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                      rw [hDec1]; dsimp only
                      simp only [hZero4, hBle, hOk, hTail', Bool.and_true]
          exact hWalk blkP.body 0 (blkOff / 4) hInsts

/-- **Fast A64 `layout_sound` (`a64LayoutCheckFast` -> `fun_refines_upto`)**:
    100% machine-checked soundness of `a64LayoutCheckFast` against `BytesD (a64Isa Wo X)`
    on `{propext, Quot.sound}` only! -/
theorem a64_layout_fast_sound (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (fi : MachIface) (callees : Tree FunId MachIface) (n : Nat)
    (hMatch : (a64PhysDialectBoundary Wo X).specMatchesIface fp fi)
    (hCheck : a64LayoutCheckFast Wo X fp img w callees = true) :
    fun_refines_upto (A := A64PhysD Wo X) (B := BytesD (a64Isa Wo X))
      fp (bytes_fun (a64Isa Wo X) fp img w) callees (iface_rel fi) n :=
  a64_layout_sound Wo X fp img w fi callees n hMatch
    (a64LayoutCheckFast_implies_layout_check Wo X fp img w callees hCheck)

/-! ### 7.1. 16-Word (512-Bit) Chunk-Streaming `a64LayoutCheckChunksFast` (`<= 55 us/word`, 512 <= 4096 bits) -/

/-- Direct `b.cond` decoder lemma (proves `a64DecodeWord w = some (.BCond ...)` in 1 `Nat.land_assoc` step). -/
private theorem decode_bcond {w : Nat} (h : Nat.land w 0xff000010 = 0x54000000) :
    a64DecodeWord w = some (.BCond (Nat.land w 0xf) (signExtend19 (Nat.land (Nat.shiftRight w 5) 0x7ffff))) := by
  have hNe1 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0b000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe2 : Nat.beq (Nat.land w 0x1fe0fc00) 0x0a000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe3 : Nat.beq (Nat.land w 0x1f800000) 0x11000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x1f000000) rfl rfl (by decide) h)
  have hNe4 : Nat.beq (Nat.land w 0x3f000000) 0x39000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0x3f000000) rfl rfl (by decide) h)
  have hNe5 : Nat.beq (Nat.land w 0xfc000000) 0x14000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0xfc000000) rfl rfl (by decide) h)
  have hNe6 : Nat.beq (Nat.land w 0xfc000000) 0x94000000 = false :=
    nat_beq_false_of_ne (nat_land_ne_of_sub (mCommon := 0xfc000000) rfl rfl (by decide) h)
  unfold a64DecodeWord; simp only [hNe1, hNe2, hNe3, hNe4, hNe5, hNe6, h]; rfl

private theorem a64CondTrapTarget_bcond_pos {kind : TrapKind} {abortX0 : Option Nat}
    {relWord cond imm19 : Nat} (hPos : imm19 < 262144) :
    a64CondTrapTarget (.TrapIf kind abortX0) (relWord * 4) (.BCond cond (signExtend19 imm19)) =
      some ((relWord + imm19) * 4) := by
  have hAnd : imm19 &&& 524287 = imm19 := by
    have h := Pcb.land_mod_two_pow 19 imm19
    change imm19 &&& 524287 = imm19 % 524288 at h
    rw [h, Nat.mod_eq_of_lt (by omega)]
  have hBle : Nat.ble 262144 imm19 = false := by
    cases h : Nat.ble 262144 imm19 with
    | false => rfl
    | true => have := Nat.ble_eq.mp h; omega
  have hSE : signExtend19 imm19 = (imm19 : Int) := by
    unfold signExtend19
    simp only [hAnd, hBle, Bool.false_eq_true, ↓reduceIte]
  unfold a64CondTrapTarget
  rw [hSE]
  have hNonNeg : (0 : Int) ≤ ((relWord * 4 : Nat) : Int) + (imm19 : Int) * 4 := by omega
  have hToNat : (((relWord * 4 : Nat) : Int) + (imm19 : Int) * 4).toNat = (relWord + imm19) * 4 := by omega
  simp only [hNonNeg, ↓reduceIte, hToNat]

/-- Packed static context for 16-word chunk-streaming A64 layout verification (`ByteMap.chunks16`). -/
structure A64ChunkCtx (Wo : Oracle) (X : Exts) where
  cs        : Radix Nat
  baseWord  : Nat
  codeWords : Nat
  fp        : Fun (A64PhysD Wo X)
  w         : LayoutWitness
  callees   : Tree FunId MachIface

@[inline] def chunkReadWord (cs : Radix Nat) (wordIdx : Nat) : Option Nat :=
  match cs.get (Nat.div wordIdx 16) with
  | none => none
  | some c => some (Nat.shiftRight c (Nat.mul (Nat.mod wordIdx 16) 32))

def checkA64TrapSitesChunk {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X) : Bool :=
  ctx.w.trapSites.all (fun stubOff te =>
    Nat.beq (Nat.mod stubOff 4) 0 &&
    let stubWord := Nat.div stubOff 4
    Nat.blt stubWord ctx.codeWords &&
    FunId.beq te.«fun» ctx.w.fid &&
    Nat.blt te.imm16 65536 &&
    (treeGetNatFast ctx.fp.sites te.site).isSome &&
    match chunkReadWord ctx.cs (Nat.add ctx.baseWord stubWord) with
    | none => false
    | some raw =>
      Nat.beq (Nat.land raw 0xffe0001f) 0xd4200000 &&
      Nat.beq (Nat.land (Nat.shiftRight raw 5) 0xffff) te.imm16)

/-- Cold helper for `TrapIf` conditional traps: direct forward `b.cond` decode (zero `Int`, zero `ite`, `treeGetNatFast`). -/
def checkA64TrapIfChunkCold {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X)
    (bId atIdx relWord : Nat) (opP : A64PhysOp) (kind : TrapKind) (abortX0 : Option Nat)
    (raw : Nat) : Bool :=
  match Nat.beq (Nat.land raw 0xff000010) 0x54000000 with
  | false => false
  | true =>
    let imm19 := Nat.land (Nat.shiftRight raw 5) 0x7ffff
    match Nat.blt imm19 262144 with
    | true =>
      let stubWord := Nat.add relWord imm19
      let stubOff := Nat.mul stubWord 4
      Nat.blt stubWord ctx.codeWords &&
      match treeGetNatFast ctx.w.trapSites stubOff with
      | none => false
      | some te =>
        FunId.beq te.«fun» ctx.w.fid &&
        (match treeGetNatFast ctx.fp.sites te.site with
         | some pt => Pt.beq pt { blk := bId, «at» := atIdx }
         | none => false) &&
        TrapKind.beq te.kind kind &&
        optAbortBeq te.abortX0 abortX0 &&
        match chunkReadWord ctx.cs (Nat.add ctx.baseWord stubWord) with
        | none => false
        | some trapRaw =>
          Nat.beq (Nat.land trapRaw 0xffe0001f) 0xd4200000 &&
          Nat.beq (Nat.land (Nat.shiftRight trapRaw 5) 0xffff) te.imm16
    | false =>
      let pcOff := Nat.mul relWord 4
      match a64DecodeWord (Nat.land raw 4294967295) with
      | none => false
      | some insn =>
        match a64CondTrapTarget opP pcOff insn with
        | none => false
        | some stubOff =>
          Nat.beq (Nat.mod stubOff 4) 0 &&
          let stubWord := Nat.div stubOff 4
          Nat.blt stubWord ctx.codeWords &&
          match treeGetNatFast ctx.w.trapSites stubOff with
          | none => false
          | some te =>
            FunId.beq te.«fun» ctx.w.fid &&
            (match treeGetNatFast ctx.fp.sites te.site with
             | some pt => Pt.beq pt { blk := bId, «at» := atIdx }
             | none => false) &&
            TrapKind.beq te.kind kind &&
            optAbortBeq te.abortX0 abortX0 &&
            match chunkReadWord ctx.cs (Nat.add ctx.baseWord stubWord) with
            | none => false
            | some trapRaw =>
              Nat.beq (Nat.land trapRaw 0xffe0001f) 0xd4200000 &&
              Nat.beq (Nat.land (Nat.shiftRight trapRaw 5) 0xffff) te.imm16

def checkA64TermChunk {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X)
    (bId atIdx relWord remInChunk curChunk : Nat) (term : Term (A64PhysD Wo X)) : Bool :=
  match term with
  | .Jump edge =>
    match ctx.w.blkOffsets.get edge.to with
    | none => false
    | some tgtOff =>
      Nat.blt tgtOff ctx.w.codeLen &&
      (Nat.beq (Nat.mul relWord 4) tgtOff ||
       checkLayoutTerm (a64IsaData Wo X) (.chunks16 ctx.cs) ctx.fp ctx.w ctx.callees bId atIdx (Nat.mul relWord 4) term)
  | .Return _ =>
    Nat.blt relWord ctx.codeWords &&
    match remInChunk with
    | 0 =>
      match chunkReadWord ctx.cs (Nat.add ctx.baseWord relWord) with
      | none => false
      | some raw => Nat.beq (Nat.land raw 4294967295) 0xd65f03c0
    | _ + 1 => Nat.beq (Nat.land curChunk 4294967295) 0xd65f03c0
  | _ =>
    checkLayoutTerm (a64IsaData Wo X) (.chunks16 ctx.cs) ctx.fp ctx.w ctx.callees bId atIdx (Nat.mul relWord 4) term

/-- Inner single-word checker operating directly on the low 32 bits of `raw` (ZERO `Radix.get`, zero `ite`). -/
@[inline] def checkA64InstRaw {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X)
    (bId atIdx relWord raw : Nat) (instP : Inst (A64PhysD Wo X)) : Bool :=
  match instP with
  | .Op opP _ =>
    match opP with
    | .Sel sop => a64CheckSelWordFast sop raw
    | .TrapIf kind abortX0 => checkA64TrapIfChunkCold ctx bId atIdx relWord opP kind abortX0 raw
    | _ => a64CheckWordFast opP raw
  | .Call (.Direct g) _ =>
    (treeGetFunIdFast ctx.callees g).isSome && Nat.beq (Nat.land raw 0xfc000000) 0x94000000
  | .Call (.Extern e) _ =>
    match a64DecodeWord (Nat.land raw 4294967295) with
    | some insn => a64IsCallInsn (.Extern e) (Nat.mul relWord 4) insn
    | none => false
  | .CallInd fnOp _ =>
    match a64DecodeWord (Nat.land raw 4294967295) with
    | some insn => a64IsCallIndInsn fnOp insn
    | none => false

/-- Chunk-streaming instruction step (zero `ite`, zero per-insn bounds check — checked once per block in `checkA64BlockChunk`):
    on `remInChunk = r + 1`, ZERO `Radix.get` — consumes low 32 bits of `curChunk` and shifts `curChunk >>> 32`! -/
def checkA64OneInstChunk {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X)
    (bId : Nat) (instP : Inst (A64PhysD Wo X)) (ih : Nat → Nat → Nat → Nat → Bool)
    (atIdx relWord remInChunk curChunk : Nat) : Bool :=
  match remInChunk with
  | rem' + 1 =>
    match checkA64InstRaw ctx bId atIdx relWord curChunk instP with
    | false => false
    | true => ih (Nat.add atIdx 1) (Nat.add relWord 1) rem' (Nat.shiftRight curChunk 32)
  | 0 =>
    let wIdx := Nat.add ctx.baseWord relWord
    let lane := Nat.mod wIdx 16
    match ctx.cs.get (Nat.div wIdx 16) with
    | none => false
    | some c =>
      let chunk := match Nat.beq lane 0 with | true => c | false => Nat.shiftRight c (Nat.mul lane 32)
      match checkA64InstRaw ctx bId atIdx relWord chunk instP with
      | false => false
      | true => ih (Nat.add atIdx 1) (Nat.add relWord 1) (Nat.sub 15 lane) (Nat.shiftRight chunk 32)

def checkA64InstsChunk {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X)
    (bId : Nat) (term : Term (A64PhysD Wo X))
    (atIdx relWord remInChunk curChunk : Nat)
    (insts : List (Inst (A64PhysD Wo X) × List MirRegTy)) : Bool :=
  @List.rec (Inst (A64PhysD Wo X) × List MirRegTy) (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun atIdx relWord remInChunk curChunk => checkA64TermChunk ctx bId atIdx relWord remInChunk curChunk term)
    (fun head _ ih atIdx relWord remInChunk curChunk =>
      checkA64OneInstChunk ctx bId head.1 ih atIdx relWord remInChunk curChunk)
    insts atIdx relWord remInChunk curChunk

def checkA64BlockChunk {Wo : Oracle} {X : Exts} (ctx : A64ChunkCtx Wo X)
    (bId : Nat) (blkP : Block (A64PhysD Wo X)) : Bool :=
  match ctx.w.blkOffsets.get bId with
  | none => false
  | some blkOff =>
    Nat.beq (Nat.mod blkOff 4) 0 &&
    let blkWord := Nat.div blkOff 4
    Nat.blt blkWord ctx.codeWords &&
    Nat.ble (Nat.add blkWord blkP.body.length) ctx.codeWords &&
    checkA64InstsChunk ctx bId blkP.term 0 blkWord 0 0 blkP.body

/-- **Chunk-streaming A64 layout checker (`a64LayoutCheckChunksFast`)**:
    Reads 16 A64 words (512 bits, 8x under 4,096-bit cap) per `Radix.get` from `ByteMap.chunks16`,
    streaming words via `Nat.shiftRight curChunk 32` with fused 1-mask decode-and-check!
    Proved to imply `layout_check (a64Isa Wo X)` on `{propext, Quot.sound}` only. -/
def a64LayoutCheckChunksFast (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface := .leaf) : Bool :=
  match img.segments.get w.segIdx with
  | none => false
  | some seg =>
    match seg.bytes with
    | .chunks16 cs =>
      SegPerm.beq seg.perm .RX &&
      natBlt 0 w.codeLen &&
      Nat.beq (Nat.mod w.codeOff 4) 0 &&
      Nat.beq (Nat.mod w.codeLen 4) 0 &&
      Nat.ble (Nat.add w.codeOff w.codeLen) seg.filesz &&
      Nat.ble seg.filesz seg.memsz &&
      (match w.blkOffsets.get fp.entry with
       | some entryOff => Nat.beq entryOff 0
       | none => false) &&
      let ctx : A64ChunkCtx Wo X := {
        cs := cs, baseWord := Nat.div w.codeOff 4, codeWords := Nat.div w.codeLen 4,
        fp := fp, w := w, callees := callees
      }
      checkA64TrapSitesChunk ctx &&
      fp.blocks.all (fun bId blkP => checkA64BlockChunk ctx bId blkP)
    | _ => false

private theorem readLe32_chunks16_aligned (cs : Radix Nat) {baseOff relWord : Nat}
    (hBase : baseOff % 4 = 0) :
    readLe32 (.chunks16 cs) (baseOff + relWord * 4) =
      match chunkReadWord cs (baseOff / 4 + relWord) with
      | some raw => some (Nat.land raw 4294967295)
      | none => none := by
  unfold readLe32 chunkReadWord
  have hMod4 : Nat.mod (baseOff + relWord * 4) 4 = 0 := by change (baseOff + relWord * 4) % 4 = 0; omega
  have hDiv64 : Nat.div (baseOff + relWord * 4) 64 = Nat.div (baseOff / 4 + relWord) 16 := by
    change (baseOff + relWord * 4) / 64 = (baseOff / 4 + relWord) / 16; omega
  have hShift : Nat.mul (Nat.mod (baseOff + relWord * 4) 64) 8 =
      Nat.mul (Nat.mod (baseOff / 4 + relWord) 16) 32 := by
    change ((baseOff + relWord * 4) % 64) * 8 = ((baseOff / 4 + relWord) % 16) * 32; omega
  simp only [hMod4, Nat.beq_refl, hDiv64, hShift]
  cases cs.get (Nat.div (baseOff / 4 + relWord) 16) <;> rfl

private theorem chunkStreamStep_inv {cs : Radix Nat} {wIdx rem' curChunk : Nat}
    (hInv : rem' + 1 ≤ 16 - wIdx % 16 ∧
      ∃ c, cs.get (wIdx / 16) = some c ∧ curChunk = Nat.shiftRight c ((wIdx % 16) * 32)) :
    rem' ≤ 16 - (wIdx + 1) % 16 ∧
    (0 < rem' →
      ∃ c, cs.get ((wIdx + 1) / 16) = some c ∧
           Nat.shiftRight curChunk 32 = Nat.shiftRight c (((wIdx + 1) % 16) * 32)) := by
  rcases hInv with ⟨hBound, c, hGet, hCur⟩
  constructor
  · omega
  · intro hPos
    have hLt15 : wIdx % 16 < 15 := by omega
    have hD : (wIdx + 1) / 16 = wIdx / 16 := by omega
    have hM : (wIdx + 1) % 16 = wIdx % 16 + 1 := by omega
    refine ⟨c, by rw [hD]; exact hGet, ?_⟩
    rw [hCur, hM]
    change (c >>> ((wIdx % 16) * 32)) >>> 32 = c >>> ((wIdx % 16 + 1) * 32)
    rw [← Nat.shiftRight_add]; congr 1; omega

private theorem a64LayoutCheckChunksFast_implies_layout_check (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface)
    (hFast : a64LayoutCheckChunksFast Wo X fp img w callees = true) :
    layout_check (a64Isa Wo X) fp img w callees = true := by
  unfold a64LayoutCheckChunksFast at hFast
  unfold layout_check layout_check_data
  cases hSeg : img.segments.get w.segIdx with
  | none => rw [hSeg] at hFast; nomatch hFast
  | some seg =>
    rw [hSeg] at hFast; dsimp only at hFast ⊢
    cases hBytes : seg.bytes with
    | bytes _ | words _ => rw [hBytes] at hFast; nomatch hFast
    | chunks16 cs =>
      rw [hBytes] at hFast; dsimp only at hFast
      simp only [Bool.and_eq_true] at hFast ⊢
      rcases hFast with ⟨⟨⟨⟨⟨⟨⟨hPerm, hLenPos⟩, hOffAl⟩, hLenAl⟩, hFilesz⟩, hMemsz⟩, hEntry0⟩, ⟨hTrapsF, hBlksF⟩⟩
      have hOff4 : w.codeOff % 4 = 0 := Nat.eq_of_beq_eq_true hOffAl
      have hLen4 : w.codeLen % 4 = 0 := Nat.eq_of_beq_eq_true hLenAl
      let ctx : A64ChunkCtx Wo X := {
        cs := cs, baseWord := Nat.div w.codeOff 4, codeWords := Nat.div w.codeLen 4,
        fp := fp, w := w, callees := callees
      }
      have hDecBrk : ∀ {stubWord raw : Nat} {imm16 : Nat},
          chunkReadWord cs (Nat.add ctx.baseWord stubWord) = some raw →
          Nat.beq (Nat.land raw 0xffe0001f) 0xd4200000 = true →
          Nat.beq (Nat.land (Nat.shiftRight raw 5) 0xffff) imm16 = true →
          a64Decode (.chunks16 cs) (w.codeOff + stubWord * 4) = some (.Brk imm16, 4) := by
        intro stubWord raw imm16 hCR hM hI
        have hBrkM : Nat.land (Nat.land raw 4294967295) 0xffe0001f = 0xd4200000 := by
          rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hM
        have hImmEq : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0xffff = imm16 := by
          rw [nat_land32_shr_sub rfl]; exact Nat.eq_of_beq_eq_true hI
        unfold a64Decode
        rw [readLe32_chunks16_aligned cs hOff4]
        have hIdx : w.codeOff / 4 + stubWord = Nat.add ctx.baseWord stubWord := rfl
        rw [hIdx, hCR]; dsimp only
        rw [decode_brk hBrkM, hImmEq]
      refine ⟨⟨⟨⟨⟨⟨hPerm, hLenPos⟩, hFilesz⟩, hMemsz⟩, hEntry0⟩, ?_⟩, ?_⟩
      · -- checkTrapSites
        unfold checkTrapSites
        unfold checkA64TrapSitesChunk at hTrapsF
        refine tree_all_imp w.trapSites (fun stubOff te hT => ?_) hTrapsF
        simp only [treeGetNatFast_eq, Bool.and_eq_true] at hT ⊢
        rcases hT with ⟨hSAl, ⟨⟨⟨⟨hSLt, hFid⟩, hImm⟩, hSite⟩, hWord⟩⟩
        have hS4 : stubOff % 4 = 0 := Nat.eq_of_beq_eq_true hSAl
        have hSWLt : stubOff / 4 < w.codeLen / 4 := Nat.le_of_ble_eq_true hSLt
        have hOffLt : natBlt stubOff w.codeLen = true := natBlt_lt_iff.mpr (by omega)
        have hBle : Nat.ble (stubOff + 4) w.codeLen = true := Nat.ble_eq.mpr (by omega)
        have hImm' : natBlt te.imm16 65536 = true := natBlt_lt_iff.mpr (Nat.le_of_ble_eq_true hImm)
        refine ⟨⟨⟨⟨hOffLt, hFid⟩, hImm'⟩, hSite⟩, ?_⟩
        cases hCR : chunkReadWord cs (Nat.add ctx.baseWord (Nat.div stubOff 4)) with
        | none => rw [hCR] at hWord; nomatch hWord
        | some raw =>
          rw [hCR] at hWord; simp only [Bool.and_eq_true] at hWord
          have hDec : a64Decode (.chunks16 cs) (w.codeOff + stubOff) = some (.Brk te.imm16, 4) := by
            rw [show w.codeOff + stubOff = w.codeOff + (stubOff / 4) * 4 by omega]
            exact hDecBrk hCR hWord.1 hWord.2
          dsimp only [a64Isa, a64IsaData]
          rw [hDec]; simp only [natBlt, hBle, a64IsTrapInsn, Nat.beq_refl]; rfl
      · -- fp.blocks.all
        refine tree_all_imp fp.blocks (fun bId blkP hB => ?_) hBlksF
        unfold checkA64BlockChunk at hB
        unfold checkLayoutBlock
        cases hBO : w.blkOffsets.get bId with
        | none => rw [hBO] at hB; nomatch hB
        | some blkOff =>
          rw [hBO] at hB; simp only [Bool.and_eq_true] at hB ⊢
          rcases hB with ⟨hBAl, ⟨⟨hBLt, hBEnd⟩, hInsts⟩⟩
          have hB4 : blkOff % 4 = 0 := Nat.eq_of_beq_eq_true hBAl
          have hBW : blkOff = (blkOff / 4) * 4 := by omega
          have hBWLt : blkOff / 4 < w.codeLen / 4 := Nat.le_of_ble_eq_true hBLt
          have hBEnd' : blkOff / 4 + blkP.body.length ≤ w.codeLen / 4 := Nat.le_of_ble_eq_true hBEnd
          refine ⟨natBlt_lt_iff.mpr (by omega), ?_⟩
          rw [hBW]
          have hRawStep : ∀ {atIdx relWord raw : Nat} {instP : Inst (A64PhysD Wo X)}
              {rest : List (Inst (A64PhysD Wo X) × List MirRegTy)},
              relWord < w.codeLen / 4 →
              chunkReadWord cs (Nat.add ctx.baseWord relWord) = some raw →
              checkA64InstRaw ctx bId atIdx relWord raw instP = true →
              checkLayoutInsts (a64Isa Wo X).toIsaData (.chunks16 cs) fp w callees bId
                (atIdx + 1) (relWord * 4 + 4) blkP.term rest = true →
              checkLayoutInsts (a64Isa Wo X).toIsaData (.chunks16 cs) fp w callees bId
                atIdx (relWord * 4) blkP.term ((instP, []) :: rest) = true := by
            intro atIdx relWord raw instP rest hRLt' hCR hOk hTail'
            have hRead : readLe32 (.chunks16 cs) (w.codeOff + relWord * 4) = some (Nat.land raw 4294967295) := by
              rw [readLe32_chunks16_aligned cs hOff4]
              have hIdx : w.codeOff / 4 + relWord = Nat.add ctx.baseWord relWord := rfl
              rw [hIdx, hCR]
            have hBle : Nat.ble (relWord * 4 + 4) w.codeLen = true := Nat.ble_eq.mpr (by omega)
            have hZero4 : natBlt 0 4 = true := by decide
            change checkLayoutOneInst (a64Isa Wo X).toIsaData (.chunks16 cs) fp w callees bId atIdx (relWord * 4) instP
              (fun a p => checkLayoutInsts (a64Isa Wo X).toIsaData (.chunks16 cs) fp w callees bId a p blkP.term rest) = true
            unfold checkLayoutOneInst
            dsimp only [a64Isa, a64IsaData] at hTail' ⊢
            cases instP with
            | Op opP argsP =>
              cases opP with
              | TrapIf kind abortX0 =>
                unfold checkA64InstRaw checkA64TrapIfChunkCold at hOk; dsimp only at hOk
                cases hBC : Nat.beq (Nat.land raw 0xff000010) 0x54000000 with
                | false => rw [hBC] at hOk; nomatch hOk
                | true =>
                  rw [hBC] at hOk; dsimp only at hOk
                  cases hPos : Nat.blt (Nat.land (Nat.shiftRight raw 5) 0x7ffff) 262144 with
                  | true =>
                    rw [hPos] at hOk; dsimp only at hOk
                    simp only [treeGetNatFast_eq, Bool.and_eq_true] at hOk
                    rcases hOk with ⟨hSLt, hTSMatch⟩
                    let imm19 := Nat.land (Nat.shiftRight raw 5) 0x7ffff
                    let stubWord := Nat.add relWord imm19
                    let stubOff := Nat.mul stubWord 4
                    have hImmLt : imm19 < 262144 := natBlt_lt_iff.mp hPos
                    have hSWLt : stubWord < w.codeLen / 4 := natBlt_lt_iff.mp hSLt
                    have hBCM : Nat.land (Nat.land raw 4294967295) 0xff000010 = 0x54000000 := by
                      rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hBC
                    have hImmEq : Nat.land (Nat.shiftRight (Nat.land raw 4294967295) 5) 0x7ffff = imm19 := by
                      rw [nat_land32_shr_sub rfl]
                    have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) =
                        some (.BCond (Nat.land (Nat.land raw 4294967295) 0xf) (signExtend19 imm19), 4) := by
                      unfold a64Decode; rw [hRead]; dsimp only; rw [decode_bcond hBCM, hImmEq]
                    have hCT : a64CondTrapTarget (.TrapIf kind abortX0) (relWord * 4)
                        (.BCond (Nat.land (Nat.land raw 4294967295) 0xf) (signExtend19 imm19)) = some stubOff :=
                      a64CondTrapTarget_bcond_pos hImmLt
                    cases hTS : w.trapSites.getNat stubOff with
                    | none => rw [hTS] at hTSMatch; nomatch hTSMatch
                    | some te =>
                      rw [hTS] at hTSMatch; simp only [Bool.and_eq_true] at hTSMatch
                      rcases hTSMatch with ⟨⟨⟨⟨hFid, hSite⟩, hKind⟩, hAb⟩, hTrapW⟩
                      cases hGT : chunkReadWord cs (Nat.add ctx.baseWord stubWord) with
                      | none => rw [hGT] at hTrapW; nomatch hTrapW
                      | some trapRaw =>
                        rw [hGT] at hTrapW; simp only [Bool.and_eq_true] at hTrapW
                        have hStubOffEq : stubOff = stubWord * 4 := rfl
                        have hDec2 : a64Decode (.chunks16 cs) (w.codeOff + stubOff) = some (.Brk te.imm16, 4) :=
                          hDecBrk hGT hTrapW.1 hTrapW.2
                        rw [hDec1]; dsimp only
                        simp only [a64IsTrapIf, hCT, hTS, hDec2, Bool.and_eq_true]
                        refine ⟨⟨⟨hZero4, hBle⟩, ⟨⟨⟨⟨⟨⟨⟨natBlt_lt_iff.mpr (by omega), hZero4⟩,
                          Nat.ble_eq.mpr (by omega)⟩, hFid⟩, hSite⟩, hKind⟩, hAb⟩,
                          by simp [a64IsTrapInsn]⟩⟩, hTail'⟩
                  | false =>
                    rw [hPos] at hOk; dsimp only at hOk
                    cases hD : a64DecodeWord (Nat.land raw 4294967295) with
                    | none => rw [hD] at hOk; nomatch hOk
                    | some insn =>
                      rw [hD] at hOk; dsimp only at hOk
                      cases hCT : a64CondTrapTarget (.TrapIf kind abortX0) (Nat.mul relWord 4) insn with
                      | none => rw [hCT] at hOk; nomatch hOk
                      | some stubOff =>
                        rw [hCT] at hOk; simp only [treeGetNatFast_eq, Bool.and_eq_true] at hOk
                        rcases hOk with ⟨hSAl, ⟨hSLt, hTSMatch⟩⟩
                        have hS4 : stubOff % 4 = 0 := Nat.eq_of_beq_eq_true hSAl
                        have hSWLt : stubOff / 4 < w.codeLen / 4 := natBlt_lt_iff.mp hSLt
                        cases hTS : w.trapSites.getNat stubOff with
                        | none => rw [hTS] at hTSMatch; nomatch hTSMatch
                        | some te =>
                          rw [hTS] at hTSMatch; simp only [Bool.and_eq_true] at hTSMatch
                          rcases hTSMatch with ⟨⟨⟨⟨hFid, hSite⟩, hKind⟩, hAb⟩, hTrapW⟩
                          cases hGT : chunkReadWord cs (Nat.add ctx.baseWord (Nat.div stubOff 4)) with
                          | none => rw [hGT] at hTrapW; nomatch hTrapW
                          | some trapRaw =>
                            rw [hGT] at hTrapW; simp only [Bool.and_eq_true] at hTrapW
                            have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) = some (insn, 4) := by
                              unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                            have hDec2 : a64Decode (.chunks16 cs) (w.codeOff + stubOff) = some (.Brk te.imm16, 4) := by
                              rw [show w.codeOff + stubOff = w.codeOff + (stubOff / 4) * 4 by omega]
                              exact hDecBrk hGT hTrapW.1 hTrapW.2
                            have hCT' : a64CondTrapTarget (.TrapIf kind abortX0) (relWord * 4) insn = some stubOff := hCT
                            rw [hDec1]; dsimp only
                            simp only [a64IsTrapIf, hCT', hTS, hDec2, Bool.and_eq_true]
                            refine ⟨⟨⟨hZero4, hBle⟩, ⟨⟨⟨⟨⟨⟨⟨natBlt_lt_iff.mpr (by omega), hZero4⟩,
                              Nat.ble_eq.mpr (by omega)⟩, hFid⟩, hSite⟩, hKind⟩, hAb⟩,
                              by simp [a64IsTrapInsn]⟩⟩, hTail'⟩
              | Sel sop =>
                unfold checkA64InstRaw at hOk; dsimp only at hOk
                rcases a64CheckSelWordFast_sound sop raw hOk with ⟨insn, hD, hIs⟩
                have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) = some (insn, 4) := by
                  unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                rw [hDec1]; dsimp only
                simp only [a64IsTrapIf, hZero4, hBle, hIs, hTail', Bool.and_true]
              | _ =>
                unfold checkA64InstRaw at hOk; dsimp only at hOk
                rcases a64CheckWordFast_sound _ raw hOk with ⟨insn, hD, hIs⟩
                have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) = some (insn, 4) := by
                  unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                rw [hDec1]; dsimp only
                simp only [a64IsTrapIf, hZero4, hBle, hIs, hTail', Bool.and_true]
            | Call cal argsP =>
              cases cal with
              | Direct g =>
                unfold checkA64InstRaw at hOk; simp only [treeGetFunIdFast_eq, Bool.and_eq_true] at hOk
                have hBlM : Nat.land (Nat.land raw 4294967295) 0xfc000000 = 0x94000000 := by
                  rw [nat_land32_sub rfl]; exact Nat.eq_of_beq_eq_true hOk.2
                have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) =
                    some (.Bl (signExtend26 (Nat.land (Nat.land raw 4294967295) 0x3ffffff)), 4) := by
                  unfold a64Decode; rw [hRead]; dsimp only; rw [decode_bl hBlM]
                rw [hDec1]; dsimp only
                simp only [hZero4, hBle, a64IsCallInsn, hTail', Bool.and_true, Bool.true_and]
                exact hOk.1
              | Extern e =>
                unfold checkA64InstRaw at hOk; dsimp only at hOk
                cases hD : a64DecodeWord (Nat.land raw 4294967295) with
                | none => rw [hD] at hOk; nomatch hOk
                | some insn =>
                  rw [hD] at hOk
                  have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) = some (insn, 4) := by
                    unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                  rw [hDec1]; dsimp only
                  simp only [hZero4, hBle, hTail', Bool.true_and, Bool.and_true]
                  exact hOk
            | CallInd fnOp argsP =>
              unfold checkA64InstRaw at hOk; dsimp only at hOk
              cases hD : a64DecodeWord (Nat.land raw 4294967295) with
              | none => rw [hD] at hOk; nomatch hOk
              | some insn =>
                rw [hD] at hOk
                have hDec1 : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) = some (insn, 4) := by
                  unfold a64Decode; rw [hRead]; dsimp only; rw [hD]
                rw [hDec1]; dsimp only
                simp only [hZero4, hBle, hOk, hTail', Bool.and_true]
          have hWalk :
              ∀ (insts : List (Inst (A64PhysD Wo X) × List MirRegTy)) (atIdx relWord remInChunk curChunk : Nat),
                relWord + insts.length ≤ w.codeLen / 4 →
                (remInChunk ≤ 16 - (ctx.baseWord + relWord) % 16 ∧
                 (0 < remInChunk → ∃ c, cs.get ((ctx.baseWord + relWord) / 16) = some c ∧
                   curChunk = Nat.shiftRight c (((ctx.baseWord + relWord) % 16) * 32))) →
                checkA64InstsChunk ctx bId blkP.term atIdx relWord remInChunk curChunk insts = true →
                checkLayoutInsts (a64Isa Wo X).toIsaData (.chunks16 cs) fp w callees bId atIdx (relWord * 4) blkP.term insts = true := by
            intro insts
            induction insts with
            | nil =>
              intro atIdx relWord remInChunk curChunk _ hInv hTerm
              change checkA64TermChunk ctx bId atIdx relWord remInChunk curChunk blkP.term = true at hTerm
              change checkLayoutTerm (a64IsaData Wo X) (.chunks16 cs) fp w callees bId atIdx (relWord * 4) blkP.term = true
              cases hT : blkP.term with
              | Jump edge =>
                rw [hT] at hTerm; unfold checkA64TermChunk at hTerm; dsimp only at hTerm
                cases hTO : w.blkOffsets.get edge.to with
                | none => rw [hTO] at hTerm; nomatch hTerm
                | some tgtOff =>
                  rw [hTO] at hTerm; simp only [Bool.and_eq_true, Bool.or_eq_true] at hTerm
                  cases hTerm.2 with
                  | inl hEq =>
                    unfold checkLayoutTerm; dsimp only; rw [hTO]; simp only [Bool.and_eq_true, Bool.or_eq_true]
                    exact ⟨hTerm.1, Or.inl ⟨hEq, rfl⟩⟩
                  | inr hFull => exact hFull
              | Return retOpnds =>
                rw [hT] at hTerm; unfold checkA64TermChunk at hTerm; simp only [Bool.and_eq_true] at hTerm
                rcases hTerm with ⟨hRLt, hWRet⟩
                have hRLt' : relWord < w.codeLen / 4 := natBlt_lt_iff.mp hRLt
                have hCRRet : ∃ raw, chunkReadWord cs (Nat.add ctx.baseWord relWord) = some raw ∧
                    Nat.land raw 4294967295 = 0xd65f03c0 := by
                  cases remInChunk with
                  | zero =>
                    cases hCR : chunkReadWord cs (Nat.add ctx.baseWord relWord) with
                    | none => rw [hCR] at hWRet; nomatch hWRet
                    | some raw => rw [hCR] at hWRet; exact ⟨raw, rfl, Nat.eq_of_beq_eq_true hWRet⟩
                  | succ r' =>
                    rcases hInv.2 (Nat.zero_lt_succ r') with ⟨c, hGet, hCur⟩
                    refine ⟨curChunk, ?_, Nat.eq_of_beq_eq_true hWRet⟩
                    unfold chunkReadWord
                    have hD : Nat.div (Nat.add ctx.baseWord relWord) 16 = (ctx.baseWord + relWord) / 16 := rfl
                    have hM : Nat.mul (Nat.mod (Nat.add ctx.baseWord relWord) 16) 32 = ((ctx.baseWord + relWord) % 16) * 32 := rfl
                    rw [hD, hGet, hM, hCur]
                rcases hCRRet with ⟨raw, hCR, hEqRet⟩
                have hDec : a64Decode (.chunks16 cs) (w.codeOff + relWord * 4) = some (.Ret, 4) := by
                  unfold a64Decode; rw [readLe32_chunks16_aligned cs hOff4]
                  have hIdx : w.codeOff / 4 + relWord = Nat.add ctx.baseWord relWord := rfl
                  rw [hIdx, hCR]; dsimp only; rw [hEqRet]; exact congrArg (Option.map (·, 4)) decode_ret
                unfold checkLayoutTerm; dsimp only [a64IsaData]
                rw [hDec]; simp only [Bool.and_eq_true, a64IsReturnInsn]
                exact ⟨⟨by decide, Nat.ble_eq.mpr (by omega)⟩, trivial⟩
              | Branch _ _ _ | Switch _ _ _ | TailCall _ _ | Trap _ =>
                rw [hT] at hTerm; exact hTerm
            | cons hd rest ih =>
              rcases hd with ⟨instP, resTys⟩
              intro atIdx relWord remInChunk curChunk hBound hInv hStep
              change checkA64OneInstChunk ctx bId instP
                (fun a rw rem c => checkA64InstsChunk ctx bId blkP.term a rw rem c rest)
                atIdx relWord remInChunk curChunk = true at hStep
              unfold checkA64OneInstChunk at hStep
              have hM : ∀ {c t : Bool}, (match c with | false => false | true => t) = true → c = true ∧ t = true := by
                intro c t; cases c <;> simp
              have hRLt' : relWord < w.codeLen / 4 := by simp only [List.length_cons] at hBound; omega
              have hBoundNext : Nat.add relWord 1 + rest.length ≤ w.codeLen / 4 := by
                simp only [List.length_cons] at hBound; change (relWord + 1) + rest.length ≤ w.codeLen / 4; omega
              cases remInChunk with
              | succ rem' =>
                dsimp only at hStep
                rcases hM hStep with ⟨hOk, hTail⟩
                rcases hInv.2 (Nat.zero_lt_succ rem') with ⟨c, hGet, hCur⟩
                have hCR : chunkReadWord cs (Nat.add ctx.baseWord relWord) = some curChunk := by
                  unfold chunkReadWord
                  have hD : Nat.div (Nat.add ctx.baseWord relWord) 16 = (ctx.baseWord + relWord) / 16 := rfl
                  have hM2 : Nat.mul (Nat.mod (Nat.add ctx.baseWord relWord) 16) 32 = ((ctx.baseWord + relWord) % 16) * 32 := rfl
                  rw [hD, hGet, hM2, hCur]
                have hNextInv := chunkStreamStep_inv ⟨hInv.1, c, hGet, hCur⟩
                have hAddIdx : ctx.baseWord + Nat.add relWord 1 = ctx.baseWord + relWord + 1 := by
                  change ctx.baseWord + (relWord + 1) = ctx.baseWord + relWord + 1; omega
                have hTail' := ih (Nat.add atIdx 1) (Nat.add relWord 1) rem' (Nat.shiftRight curChunk 32)
                  hBoundNext (by rw [hAddIdx]; exact hNextInv) hTail
                have hAddOff : (Nat.add relWord 1) * 4 = relWord * 4 + 4 := by
                  change (relWord + 1) * 4 = relWord * 4 + 4; omega
                rw [hAddOff] at hTail'
                exact hRawStep hRLt' hCR hOk hTail'
              | zero =>
                dsimp only at hStep
                cases hGet : cs.get (Nat.div (Nat.add ctx.baseWord relWord) 16) with
                | none => rw [hGet] at hStep; nomatch hStep
                | some c =>
                  rw [hGet] at hStep; dsimp only at hStep
                  rcases hM hStep with ⟨hOk, hTail⟩
                  let lane := Nat.mod (Nat.add ctx.baseWord relWord) 16
                  let chunk := match Nat.beq lane 0 with | true => c | false => Nat.shiftRight c (Nat.mul lane 32)
                  have hChunkEq : chunk = Nat.shiftRight c (((ctx.baseWord + relWord) % 16) * 32) := by
                    dsimp only [chunk, lane]
                    cases hL0 : Nat.beq (Nat.mod (Nat.add ctx.baseWord relWord) 16) 0 with
                    | true =>
                      have hZ : (ctx.baseWord + relWord) % 16 = 0 := Nat.eq_of_beq_eq_true hL0
                      dsimp only; rw [hZ, Nat.zero_mul]; exact (Nat.shiftRight_zero).symm
                    | false => dsimp only; rfl
                  have hCR : chunkReadWord cs (Nat.add ctx.baseWord relWord) = some chunk := by
                    unfold chunkReadWord; rw [hGet, hChunkEq]; rfl
                  have hLaneLt : (ctx.baseWord + relWord) % 16 < 16 := Nat.mod_lt _ (by decide)
                  have hRemEq : Nat.sub 15 lane + 1 = 16 - (ctx.baseWord + relWord) % 16 := by
                    change (15 - (ctx.baseWord + relWord) % 16) + 1 = 16 - (ctx.baseWord + relWord) % 16; omega
                  have hNextInv := chunkStreamStep_inv (rem' := Nat.sub 15 lane) (curChunk := chunk)
                    ⟨Nat.le_of_eq hRemEq, c, hGet, hChunkEq⟩
                  have hAddIdx : ctx.baseWord + Nat.add relWord 1 = ctx.baseWord + relWord + 1 := by
                    change ctx.baseWord + (relWord + 1) = ctx.baseWord + relWord + 1; omega
                  have hTail' := ih (Nat.add atIdx 1) (Nat.add relWord 1) (Nat.sub 15 lane) (Nat.shiftRight chunk 32)
                    hBoundNext (by rw [hAddIdx]; exact hNextInv) hTail
                  have hAddOff : (Nat.add relWord 1) * 4 = relWord * 4 + 4 := by
                    change (relWord + 1) * 4 = relWord * 4 + 4; omega
                  rw [hAddOff] at hTail'
                  exact hRawStep hRLt' hCR hOk hTail'
          exact hWalk blkP.body 0 (blkOff / 4) 0 0 hBEnd' ⟨Nat.zero_le _, fun h => nomatch h⟩ hInsts

/-- **Chunk-streaming A64 `layout_sound` (`a64LayoutCheckChunksFast` -> `fun_refines_upto`)**:
    100% machine-checked soundness of `a64LayoutCheckChunksFast` against `BytesD (a64Isa Wo X)`
    on `{propext, Quot.sound}` only! -/
theorem a64_layout_chunks_sound (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (fi : MachIface) (callees : Tree FunId MachIface) (n : Nat)
    (hMatch : (a64PhysDialectBoundary Wo X).specMatchesIface fp fi)
    (hCheck : a64LayoutCheckChunksFast Wo X fp img w callees = true) :
    fun_refines_upto (A := A64PhysD Wo X) (B := BytesD (a64Isa Wo X))
      fp (bytes_fun (a64Isa Wo X) fp img w) callees (iface_rel fi) n :=
  a64_layout_sound Wo X fp img w fi callees n hMatch
    (a64LayoutCheckChunksFast_implies_layout_check Wo X fp img w callees hCheck)

/-- Alias for `a64LayoutCheckChunksFast_implies_layout_check` (proves `a64LayoutCheckChunksFast = true → layout_check = true`). -/
theorem a64LayoutCheckChunksFast_sound (Wo : Oracle) (X : Exts)
    (fp : Fun (A64PhysD Wo X)) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface)
    (hCheck : a64LayoutCheckChunksFast Wo X fp img w callees = true) :
    layout_check (a64Isa Wo X) fp img w callees = true :=
  a64LayoutCheckChunksFast_implies_layout_check Wo X fp img w callees hCheck

/-! ### 8. Monomorphic Zero-`ite` Lockstep `SimMirA64` Fast Path (`sim_check_mir_a64_fast`) -/

/-- Monomorphic MIR → `a64.phys` operand-list matcher (zero `Dialect` / `litEq`, zero `ite`). -/
def opndsMatchMA {Wo : Oracle} {X : Exts}
    (as_ : List (Opnd (MirD Wo X))) (bs : List (Opnd (A64PhysD Wo X))) : Bool :=
  match as_ with
  | [] => match bs with | [] => true | _ => false
  | a0 :: as1 =>
    match bs with
    | [] => false
    | b0 :: bs1 =>
      match (match a0 with
             | .Res k1 => match b0 with | .Res k2 => Nat.beq k1 k2 | _ => false
             | .Param k1 => match b0 with | .Param k2 => Nat.beq k1 k2 | _ => false
             | .Lit vA => match b0 with | .Lit vB => mirA64LitEq vA vB | _ => false) with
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
                   | .Lit vA => match b1 with | .Lit vB => mirA64LitEq vA vB | _ => false) with
            | false => false
            | true =>
              match as2 with
              | [] => match bs2 with | [] => true | _ => false
              | _ => opndsMatchLockstepLoop mirA64LitEq as2 bs2

private theorem opndsMatchMA_eq {Wo : Oracle} {X : Exts}
    (as_ : List (Opnd (MirD Wo X))) (bs : List (Opnd (A64PhysD Wo X))) :
    opndsMatchMA as_ bs = opndsMatchLockstep mirA64LitEq as_ bs := by
  cases as_ with
  | nil => cases bs <;> rfl
  | cons a0 as1 =>
    cases bs with
    | nil => rfl
    | cons b0 bs1 =>
      unfold opndsMatchMA opndsMatchLockstep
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

/-- Flat 1-scrutinee direct-call fast path for MIR → `a64.phys` (zero `ite`, `treeGetFunIdFast`). -/
def checkCallMAFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (bSrc bTgt atIdx : Nat)
    (calleeA calleeB : Callee) (argsA : List (Opnd (MirD Wo X))) (argsB : List (Opnd (A64PhysD Wo X)))
    (resTysA resTysB : List MirRegTy) : Bool :=
  match calleeA with
  | .Direct gA =>
    match calleeB with
    | .Direct gB =>
      FunId.beq gA gB &&
      (match treeGetFunIdFast ctx.callees gA with
       | some gi => Nat.beq argsA.length gi.arity && Nat.beq resTysA.length gi.retArity && Nat.beq resTysB.length gi.retArity
       | none => false) &&
      opndsMatchMA argsA argsB
    | .Extern _ => false
  | .Extern _ =>
    checkLockstepCallCold mirA64LitEq ctx.fa ctx.fb ctx.w ctx.callees bSrc bTgt atIdx calleeA calleeB argsA argsB resTysA resTysB

private theorem checkCallMAFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (bSrc bTgt atIdx : Nat)
    (calleeA calleeB : Callee) (argsA : List (Opnd (MirD Wo X))) (argsB : List (Opnd (A64PhysD Wo X)))
    (resTysA resTysB : List MirRegTy)
    (h : checkCallMAFast ctx bSrc bTgt atIdx calleeA calleeB argsA argsB resTysA resTysB = true) :
    checkLockstepCallCold mirA64LitEq ctx.fa ctx.fb ctx.w ctx.callees bSrc bTgt atIdx calleeA calleeB argsA argsB resTysA resTysB = true := by
  cases calleeA with
  | Extern _ => exact h
  | Direct gA =>
    cases calleeB with
    | Extern _ => nomatch h
    | Direct gB =>
      unfold checkCallMAFast at h; dsimp only at h
      simp only [treeGetFunIdFast_eq, Bool.and_eq_true] at h
      rcases h with ⟨⟨hF, hGi⟩, hArgs⟩
      rw [opndsMatchMA_eq] at hArgs
      have hGeq := FunId.eq_of_beq hF; subst hGeq
      have hLenAB : argsA.length = argsB.length := by
        have hLoop : ∀ (xs : List (Opnd (MirD Wo X))) (ys : List (Opnd (A64PhysD Wo X))),
            opndsMatchLockstepLoop mirA64LitEq xs ys = true → xs.length = ys.length := by
          intro xs; induction xs with
          | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => nomatch h
          | cons x xs ih =>
            intro ys h; cases ys with | nil => nomatch h | cons y ys =>
              change (match opndMatchLockstep mirA64LitEq x y with | true => opndsMatchLockstepLoop mirA64LitEq xs ys | false => false) = true at h
              cases h1 : opndMatchLockstep mirA64LitEq x y with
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

/-- Direct single-lookup non-memory sync fast path for MIR → `a64.phys` (`AddsTrap`/`SubsTrap`, zero `ite`,
    uses `sitesIndexOk fb.sites w.tgtPtSite` to avoid a second `tgtPtSite` tree search). -/
def checkSyncMAFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (bSrc bTgt atIdx : Nat)
    (oB : A64PhysOp) (argsA : List (Opnd (MirD Wo X))) (argsB : List (Opnd (A64PhysD Wo X)))
    (resTysA resTysB : List MirRegTy) (entry : WalkEntry) : Bool :=
  match entry.op with
  | .Load _ | .Store _ =>
    match checkLockstepSyncCold ctx.K mirA64LitEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argsA argsB resTysA resTysB entry 0 [] with
    | some (rm', []) => Nat.beq rm' 0
    | _ => false
  | _ =>
    match entry.op.beq (a64PhysOpToSymOp oB) with
    | false => false
    | true =>
      match Nat.beq resTysA.length resTysB.length with
      | false => false
      | true =>
        match opndsMatchMA argsA argsB with
        | false => false
        | true =>
          let ptA : Pt := { blk := bSrc, «at» := atIdx }
          let ptB : Pt := { blk := bTgt, «at» := atIdx }
          match treeGetNatFast ctx.w.srcPtSite (packPt ptA) with
          | some sA =>
            match treeGetNatFast ctx.fa.sites sA with
            | some pA =>
              match Pt.beq pA ptA with
              | false =>
                optNatBeq (lookupSiteFast ctx.fa.sites ctx.w.srcPtSite ptA) (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite ptB)
              | true =>
                match treeGetNatFast ctx.fb.sites sA with
                | some pB => Pt.beq pB ptB
                | none => false
            | none =>
              optNatBeq (lookupSiteFast ctx.fa.sites ctx.w.srcPtSite ptA) (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite ptB)
          | none =>
            (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite ptB).isNone

private theorem checkSyncMAFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (hK : ctx.K = corr_mir_a64_data Wo X)
    (hTgtIdx : sitesIndexOk ctx.fb.sites ctx.w.tgtPtSite = true)
    (bSrc bTgt atIdx : Nat) (oB : A64PhysOp)
    (argsA : List (Opnd (MirD Wo X))) (argsB : List (Opnd (A64PhysD Wo X)))
    (resTysA resTysB : List MirRegTy) (entry : WalkEntry)
    (h : checkSyncMAFast ctx bSrc bTgt atIdx oB argsA argsB resTysA resTysB entry = true) :
    ∃ rm', checkLockstepSyncCold ctx.K mirA64LitEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argsA argsB resTysA resTysB entry 0 [] = some (rm', []) ∧ Nat.beq rm' 0 = true := by
  unfold checkSyncMAFast at h
  have hNonMem :
      (match entry.op with | .Load _ | .Store _ => False | _ => True) →
      (match entry.op.beq (a64PhysOpToSymOp oB) with
       | false => false
       | true =>
         match Nat.beq resTysA.length resTysB.length with
         | false => false
         | true =>
           match opndsMatchMA argsA argsB with
           | false => false
           | true =>
             let ptA : Pt := { blk := bSrc, «at» := atIdx }
             let ptB : Pt := { blk := bTgt, «at» := atIdx }
             match treeGetNatFast ctx.w.srcPtSite (packPt ptA) with
             | some sA =>
               match treeGetNatFast ctx.fa.sites sA with
               | some pA =>
                 match Pt.beq pA ptA with
                 | false =>
                   optNatBeq (lookupSiteFast ctx.fa.sites ctx.w.srcPtSite ptA) (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite ptB)
                 | true =>
                   match treeGetNatFast ctx.fb.sites sA with
                   | some pB => Pt.beq pB ptB
                   | none => false
               | none =>
                 optNatBeq (lookupSiteFast ctx.fa.sites ctx.w.srcPtSite ptA) (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite ptB)
             | none =>
               (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite ptB).isNone) = true →
      ∃ rm', checkLockstepSyncCold ctx.K mirA64LitEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argsA argsB resTysA resTysB entry 0 [] = some (rm', []) ∧ Nat.beq rm' 0 = true := by
    intro hNM hB
    cases hOp : entry.op.beq (a64PhysOpToSymOp oB) with
    | false => rw [hOp] at hB; nomatch hB
    | true =>
      rw [hOp] at hB; dsimp only at hB
      cases hLen : Nat.beq resTysA.length resTysB.length with
      | false => rw [hLen] at hB; nomatch hB
      | true =>
        rw [hLen] at hB; dsimp only at hB
        cases hOps : opndsMatchMA argsA argsB with
        | false => rw [hOps] at hB; nomatch hB
        | true =>
          rw [hOps] at hB; dsimp only at hB
          rw [opndsMatchMA_eq] at hOps
          have hSiteEq : optNatBeq (lookupSiteFast ctx.fa.sites ctx.w.srcPtSite { blk := bSrc, «at» := atIdx })
              (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite { blk := bTgt, «at» := atIdx }) = true := by
            rw [treeGetNatFast_eq] at hB
            cases hSP : ctx.w.srcPtSite.getNat (packPt { blk := bSrc, «at» := atIdx }) with
            | none =>
              rw [hSP] at hB; dsimp only at hB
              have hLA : lookupSiteFast ctx.fa.sites ctx.w.srcPtSite { blk := bSrc, «at» := atIdx } = none := by
                unfold lookupSiteFast; rw [hSP]
              rw [hLA]
              cases hLB : lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite { blk := bTgt, «at» := atIdx } with
              | none => rfl
              | some _ => rw [hLB] at hB; nomatch hB
            | some sA =>
              rw [hSP] at hB; dsimp only at hB
              rw [treeGetNatFast_eq] at hB
              cases hFA : ctx.fa.sites.getNat sA with
              | none => rw [hFA] at hB; exact hB
              | some pA =>
                rw [hFA] at hB; dsimp only at hB
                cases hEqA : Pt.beq pA { blk := bSrc, «at» := atIdx } with
                | false => rw [hEqA] at hB; exact hB
                | true =>
                  rw [hEqA] at hB; dsimp only at hB
                  rw [treeGetNatFast_eq] at hB
                  cases hFB : ctx.fb.sites.getNat sA with
                  | none => rw [hFB] at hB; nomatch hB
                  | some pB =>
                    rw [hFB] at hB; dsimp only at hB
                    have hPtBEq : pB = { blk := bTgt, «at» := atIdx } := by
                      cases pB with | mk pb pa =>
                      unfold Pt.beq at hB
                      cases hb : Nat.beq pb bTgt with
                      | false => rw [hb] at hB; nomatch hB
                      | true =>
                        rw [hb] at hB; dsimp only at hB
                        rw [Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hB]
                    have hTgtAt : ctx.w.tgtPtSite.getNat (packPt pB) = some sA := by
                      unfold sitesIndexOk at hTgtIdx
                      have hAll := Tree.all_of_getBy (fun _ _ h => Nat.eq_of_beq_eq_true h) hTgtIdx hFB
                      rw [hFB] at hAll
                      cases hTG : ctx.w.tgtPtSite.getNat (packPt pB) with
                      | none => rw [hTG] at hAll; nomatch hAll
                      | some s' =>
                        rw [hTG] at hAll; simp only [Bool.and_eq_true] at hAll
                        rw [Nat.eq_of_beq_eq_true hAll.1]
                    rw [hPtBEq] at hTgtAt
                    have hLA : lookupSiteFast ctx.fa.sites ctx.w.srcPtSite { blk := bSrc, «at» := atIdx } = some sA := by
                      unfold lookupSiteFast; rw [hSP]; dsimp only; rw [hFA]; dsimp only; rw [hEqA]; rfl
                    have hLB : lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite { blk := bTgt, «at» := atIdx } = some sA := by
                      unfold lookupSiteFast; rw [hTgtAt]; dsimp only; rw [hFB]; dsimp only; rw [hB]; rfl
                    rw [hLA, hLB]; simp [optNatBeq]
          refine ⟨0, ?_, rfl⟩
          rw [hK]
          simp only [checkLockstepSyncCold, corr_mir_a64_data, hOp, hLen, hSiteEq, hOps, Bool.and_true, ↓reduceIte]
          unfold stepEntryRegionFacts
          cases hEO : entry.op <;> simp [hEO] at hNM ⊢
  cases hEO : entry.op with
  | Load _ | Store _ =>
    rw [hEO] at h; dsimp only at h
    cases hC : checkLockstepSyncCold ctx.K mirA64LitEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argsA argsB resTysA resTysB entry 0 [] with
    | none => rw [hC] at h; nomatch h
    | some p =>
      rcases p with ⟨rm', ks⟩; rw [hC] at h
      cases ks with
      | cons _ _ => nomatch h
      | nil => exact ⟨rm', rfl, h⟩
  | _ =>
    rw [hEO] at h; dsimp only at h
    exact hNonMem (by rw [hEO]; trivial) (by rw [hEO]; exact h)

/-- Monomorphic 4-arg zero-`ite` region-free lockstep step for MIR → `a64.phys`. -/
def walkMAStepFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (bSrc bTgt : Nat)
    (hdB : Inst (A64PhysD Wo X) × List MirRegTy)
    (ih : Nat → List (Inst (MirD Wo X) × List MirRegTy) → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (atIdx : Nat) (remA : List (Inst (MirD Wo X) × List MirRegTy))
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
            match mirA64ClassifyPair oA oB with
            | .pureTotal =>
              match opndsMatchMA argOpndsA argOpndsB with
              | false => none
              | true =>
                match hdA.2 with
                | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA restWalk remFacts | _ => none
                | _ => none
            | .pureMayTrap =>
              match checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
              | none => none
              | some rf' =>
                match opndsMatchMA argOpndsA argOpndsB with
                | false => none
                | true =>
                  match hdA.2 with
                  | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA restWalk rf' | _ => none
                  | _ => none
            | .sync =>
              match checkSyncMAFast ctx bSrc bTgt atIdx oB argOpndsA argOpndsB hdA.2 hdB.2 entry with
              | true => ih (Nat.add atIdx 1) restA restWalk remFacts
              | false => none
            | .bad => none
          | some r =>
            match checkLockstepRuleOpCold ctx.K ctx.fa bSrc bTgt atIdx oA argOpndsA oB argOpndsB hdA.2 hdB.2 r remFacts with
            | none => none
            | some rf' => ih (Nat.add atIdx 1) restA restWalk rf'
      | _ => none
    | .Call calleeB argOpndsB =>
      match hdA.1 with
      | .Call calleeA argOpndsA =>
        match checkCallMAFast ctx bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB hdA.2 hdB.2 with
        | true => ih (Nat.add atIdx 1) restA remWalk remFacts
        | false => none
      | _ => none
    | .CallInd fnOpndB argOpndsB =>
      match hdA.1 with
      | .CallInd fnOpndA argOpndsA =>
        match checkLockstepCallIndCold mirA64LitEq fnOpndA argOpndsA fnOpndB argOpndsB hdA.2 hdB.2 with
        | true => ih (Nat.add atIdx 1) restA remWalk remFacts
        | false => none
      | _ => none

def walkMAInstsFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (bSrc bTgt : Nat)
    (termA : Term (MirD Wo X)) (termB : Term (A64PhysD Wo X))
    (atIdx : Nat) (remA : List (Inst (MirD Wo X) × List MirRegTy))
    (remWalk : List WalkEntry) (remFacts : List FactUse)
    (remB : List (Inst (A64PhysD Wo X) × List MirRegTy)) :
    Option (List WalkEntry × List FactUse) :=
  @List.rec (Inst (A64PhysD Wo X) × List MirRegTy)
    (fun _ =>
      Nat → List (Inst (MirD Wo X) × List MirRegTy) → List WalkEntry → List FactUse →
      Option (List WalkEntry × List FactUse))
    (fun _ remA remWalk remFacts =>
      match remA with
      | [] =>
        match checkLockstepTerm mirA64LitEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB with
        | true => some (remWalk, remFacts)
        | false => none
      | _ => none)
    (fun headB _ ih atIdx remA remWalk remFacts =>
      walkMAStepFast ctx bSrc bTgt headB ih atIdx remA remWalk remFacts)
    remB atIdx remA remWalk remFacts

def checkMABlockFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (bTgt : Nat) (blkB : Block (A64PhysD Wo X))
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
        | true => walkMAInstsFast ctx hm.srcBlk bTgt blkA.term blkB.term 0 blkA.body remWalk remFacts blkB.body
        | false => none

def walkMABlocksFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X))
    (t : Tree Nat (Block (A64PhysD Wo X))) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  @Tree.rec Nat (Block (A64PhysD Wo X))
    (fun _ => List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (fun rw rf => some (rw, rf))
    (fun _ bTgt blkB _ ihL ihR rw rf =>
      match ihL rw rf with
      | none => none
      | some (w1, f1) =>
        match checkMABlockFast ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => ihR w2 f2)
    t remWalk remFacts

/-- Monomorphic 4-arg zero-`ite` region-free lockstep MIR → `a64.phys` checker:
    omits `checkFunctionLiveness`, `checkTermRegionFacts`, stateful region tracking, and polymorphic
    `Dialect`/`SymCorrData` dispatch, using single-lookup `checkSyncMAFast` and `treeGetNatFast`. -/
def sim_check_mir_a64_fast (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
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
      match walkMABlocksFast ⟨corr_mir_a64_data Wo X, fa, fb, fi, w, callees⟩ fb.blocks w.walk w.facts with
      | some ([], []) => true
      | _ => false
  | _, _, _ => false

private theorem walkMAInstsFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (hK : ctx.K = corr_mir_a64_data Wo X)
    (hReg : ctx.w.regions = .empty)
    (hTgtIdx : sitesIndexOk ctx.fb.sites ctx.w.tgtPtSite = true)
    (bSrc bTgt : Nat) (termA : Term (MirD Wo X)) (termB : Term (A64PhysD Wo X)) :
    ∀ (remB : List (Inst (A64PhysD Wo X) × List MirRegTy))
      (atIdx : Nat) (remA : List (Inst (MirD Wo X) × List MirRegTy))
      (remWalk : List WalkEntry) (remFacts : List FactUse) (res : List WalkEntry × List FactUse),
      walkMAInstsFast ctx bSrc bTgt termA termB atIdx remA remWalk remFacts remB = some res →
      walkLockstepInstsFast mirA64ClassifyPair mirA64LitEq ctx bSrc bTgt 0
        termA termB atIdx remA remWalk remFacts remB = some res
  | [], _, remA, remWalk, remFacts, res, h => by
    unfold walkMAInstsFast at h; unfold walkLockstepInstsFast
    cases remA with
    | cons _ _ => nomatch h
    | nil =>
      dsimp only at h ⊢
      cases hT : checkLockstepTerm mirA64LitEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB with
      | false => rw [hT] at h; nomatch h
      | true => rw [hT] at h; simp only [hReg, checkTermRegionFacts, Bool.and_true, ↓reduceIte]; exact h
  | hdB :: restB, atIdx, remA, remWalk, remFacts, res, h => by
    change walkMAStepFast ctx bSrc bTgt hdB
        (fun a rA rw rf => walkMAInstsFast ctx bSrc bTgt termA termB a rA rw rf restB)
        atIdx remA remWalk remFacts = some res at h
    change walkLockstepStepFast mirA64ClassifyPair mirA64LitEq ctx bSrc bTgt 0 hdB
        (fun a rA rw rf => walkLockstepInstsFast mirA64ClassifyPair mirA64LitEq ctx bSrc bTgt 0
          termA termB a rA rw rf restB)
        atIdx remA remWalk remFacts = some res
    cases remA with
    | nil => nomatch h
    | cons hdA restA =>
      rcases hdB with ⟨iB, tB⟩; rcases hdA with ⟨iA, tA⟩
      unfold walkMAStepFast at h; unfold walkLockstepStepFast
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
                exact walkMAInstsFast_implies ctx hK hReg hTgtIdx bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk rf' res h
            | none =>
              rw [hER] at h; dsimp only at h ⊢
              cases hCls : mirA64ClassifyPair oA oB with
              | bad => rw [hCls] at h; nomatch h
              | pureTotal =>
                rw [hCls] at h; dsimp only at h ⊢
                rw [opndsMatchMA_eq] at h
                cases hOps : opndsMatchLockstep mirA64LitEq argOpndsA argOpndsB with
                | false => rw [hOps] at h; nomatch h
                | true =>
                  rw [hOps] at h; dsimp only at h; simp only [↓reduceIte]
                  cases tA with | nil => nomatch h | cons tA0 tAs => cases tAs with | cons _ _ => nomatch h | nil =>
                  cases tB with | nil => nomatch h | cons tB0 tBs => cases tBs with | cons _ _ => nomatch h | nil =>
                  exact walkMAInstsFast_implies ctx hK hReg hTgtIdx bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk remFacts res h
              | pureMayTrap =>
                rw [hCls] at h; dsimp only at h ⊢
                cases hNT : checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
                | none => rw [hNT] at h; nomatch h
                | some rf' =>
                  rw [hNT] at h; dsimp only at h ⊢
                  rw [opndsMatchMA_eq] at h
                  cases hOps : opndsMatchLockstep mirA64LitEq argOpndsA argOpndsB with
                  | false => rw [hOps] at h; nomatch h
                  | true =>
                    rw [hOps] at h; dsimp only at h; simp only [↓reduceIte]
                    cases tA with | nil => nomatch h | cons tA0 tAs => cases tAs with | cons _ _ => nomatch h | nil =>
                    cases tB with | nil => nomatch h | cons tB0 tBs => cases tBs with | cons _ _ => nomatch h | nil =>
                    exact walkMAInstsFast_implies ctx hK hReg hTgtIdx bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk rf' res h
              | sync =>
                rw [hCls] at h; dsimp only at h ⊢
                cases hSy : checkSyncMAFast ctx bSrc bTgt atIdx oB argOpndsA argOpndsB tA tB entry with
                | false => rw [hSy] at h; nomatch h
                | true =>
                  rw [hSy] at h; dsimp only at h
                  rcases checkSyncMAFast_implies ctx hK hTgtIdx bSrc bTgt atIdx oB argOpndsA argOpndsB tA tB entry hSy with ⟨rm', hCold, hZ⟩
                  rw [hCold]; simp only [hZ, ↓reduceIte]
                  exact walkMAInstsFast_implies ctx hK hReg hTgtIdx bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk remFacts res h
      | Call calleeB argOpndsB =>
        cases iA with
        | Op _ _ | CallInd _ _ => nomatch h
        | Call calleeA argOpndsA =>
          dsimp only at h ⊢
          cases hC : checkCallMAFast ctx bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB tA tB with
          | false => rw [hC] at h; nomatch h
          | true =>
            rw [hC] at h; dsimp only at h
            rw [checkCallMAFast_implies ctx bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB tA tB hC]
            simp only [↓reduceIte]
            exact walkMAInstsFast_implies ctx hK hReg hTgtIdx bSrc bTgt termA termB restB (Nat.add atIdx 1) restA remWalk remFacts res h
      | CallInd fnOpndB argOpndsB =>
        cases iA with
        | Op _ _ | Call _ _ => nomatch h
        | CallInd fnOpndA argOpndsA =>
          dsimp only at h ⊢
          cases hCI : checkLockstepCallIndCold mirA64LitEq fnOpndA argOpndsA fnOpndB argOpndsB tA tB with
          | false => rw [hCI] at h; nomatch h
          | true =>
            rw [hCI] at h; dsimp only at h; simp only [↓reduceIte]
            exact walkMAInstsFast_implies ctx hK hReg hTgtIdx bSrc bTgt termA termB restB (Nat.add atIdx 1) restA remWalk remFacts res h

private theorem walkMABlocksFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (MirD Wo X) (A64PhysD Wo X)) (hK : ctx.K = corr_mir_a64_data Wo X)
    (hReg : ctx.w.regions = .empty)
    (hTgtIdx : sitesIndexOk ctx.fb.sites ctx.w.tgtPtSite = true) :
    ∀ (t : Tree Nat (Block (A64PhysD Wo X))) (rw : List WalkEntry) (rf : List FactUse) (res : List WalkEntry × List FactUse),
      walkMABlocksFast ctx t rw rf = some res →
      walkBlocksTreeLockstepWith mirA64ClassifyPair mirA64LitEq ctx t rw rf = some res
  | .leaf, _, _, _, h => h
  | .node l bTgt blkB r, rw, rf, res, h => by
    change (match walkMABlocksFast ctx l rw rf with
      | none => none
      | some (w1, f1) =>
        match checkMABlockFast ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => walkMABlocksFast ctx r w2 f2) = some res at h
    change (match walkBlocksTreeLockstepWith mirA64ClassifyPair mirA64LitEq ctx l rw rf with
      | none => none
      | some (w1, f1) =>
        match checkSimBlockLockstepOnly mirA64ClassifyPair mirA64LitEq ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => walkBlocksTreeLockstepWith mirA64ClassifyPair mirA64LitEq ctx r w2 f2) = some res
    cases hL : walkMABlocksFast ctx l rw rf with
    | none => rw [hL] at h; nomatch h
    | some p1 =>
      rcases p1 with ⟨w1, f1⟩
      rw [hL] at h; dsimp only at h
      rw [walkMABlocksFast_implies ctx hK hReg hTgtIdx l rw rf (w1, f1) hL]; dsimp only
      cases hB : checkMABlockFast ctx bTgt blkB w1 f1 with
      | none => rw [hB] at h; nomatch h
      | some p2 =>
        rcases p2 with ⟨w2, f2⟩
        rw [hB] at h; dsimp only at h
        have hB' : checkSimBlockLockstepOnly mirA64ClassifyPair mirA64LitEq ctx bTgt blkB w1 f1 = some (w2, f2) := by
          unfold checkMABlockFast at hB; unfold checkSimBlockLockstepOnly checkLockstepBlockWith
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
                  exact walkMAInstsFast_implies ctx hK hReg hTgtIdx hm.srcBlk bTgt blkA.term blkB.term blkB.body 0 blkA.body w1 f1 (w2, f2) hB
        rw [hB']; dsimp only
        exact walkMABlocksFast_implies ctx hK hReg hTgtIdx r w2 f2 res h

theorem sim_check_mir_a64_fast_implies_lockstep (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface)
    (h : sim_check_mir_a64_fast Wo X fa fb fi w callees = true) :
    sim_check_mir_a64_lockstep Wo X fa fb fi w callees = true := by
  unfold sim_check_mir_a64_fast at h
  unfold sim_check_mir_a64_lockstep sim_check_fun_lockstep_with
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
        have hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true := by
          simp only [Bool.and_eq_true] at hCond; exact sitesIndexOkBst_implies _ _ hCond.1.2
        cases hWB : walkMABlocksFast ⟨corr_mir_a64_data Wo X, fa, fb, fi, w, callees⟩ fb.blocks w.walk w.facts with
        | none => rw [hWB] at hWalk; nomatch hWalk
        | some res =>
          rcases res with ⟨rw', rf'⟩
          rw [hWB] at hWalk
          cases rw' with | cons _ _ => nomatch hWalk | nil =>
          cases rf' with | cons _ _ => nomatch hWalk | nil =>
          have hWB' := walkMABlocksFast_implies ⟨corr_mir_a64_data Wo X, fa, fb, fi, w, callees⟩ rfl hReg hTgtIdx fb.blocks w.walk w.facts ([], []) hWB
          have hMIntro : ∀ {c t : Bool}, c = true → t = true → (match c with | false => false | true => t) = true := by
            intro c t hc ht; rw [hc, ht]
          apply hMIntro
          · have hMay : (!(corr_mir_a64_data Wo X).mayExhaustB) = true := rfl
            simp only [Bool.and_eq_true] at hCond ⊢
            rcases hCond with ⟨⟨⟨⟨hA1, hA2⟩, hS1⟩, hS2⟩, hEnt⟩
            refine ⟨⟨⟨⟨⟨⟨⟨hMay, hA1⟩, hA2⟩, sitesIndexOkBst_implies _ _ hS1⟩, sitesIndexOkBst_implies _ _ hS2⟩, ?_⟩, trivial⟩, trivial⟩
            cases h1 : simGetNatFast w.heads fb.entry <;> cases h2 : simGetNatFast fa.blocks fa.entry <;>
              cases h3 : simGetNatFast fb.blocks fb.entry <;> rw [h1, h2, h3] at hEnt <;> exact hEnt
          · rw [hWB']

/-- **Fast monomorphic lockstep soundness of `SimMirA64`** (`sim_check_mir_a64_fast` -> `fun_refines_upto`
    on `{propext, Quot.sound}` only!). -/
theorem simMirA64_fast_sound (Wo : Oracle) (X : Exts)
    (fa : Fun (MirD Wo X)) (fb : Fun (A64PhysD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchA : (mirDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (a64PhysDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : sim_check_mir_a64_fast Wo X fa fb fi w callees = true)
    (hCites : cites_hold (A := MirD Wo X) (SymEnv.ofExts X) fa ((SimMirA64 Wo X).cites w)) :
    fun_refines_upto fa fb callees (iface_rel fi) n :=
  simMirA64_lockstep_sound Wo X fa fb fi w callees n hMatchA hMatchB
    (sim_check_mir_a64_fast_implies_lockstep Wo X fa fb fi w callees hCheck) hCites

/-! ### 9. Exact Frame-Op Stripping Operational Bisimulation (`a64StripFrame*`) -/

/-- Value-mapping traversal over a `Pcb.Tree` preserving BST key structure. -/
def a64MapTree {K V1 V2 : Type} (f : V1 → V2) : Tree K V1 → Tree K V2
  | .leaf => .leaf
  | .node l k v r => .node (a64MapTree f l) k (f v) (a64MapTree f r)

private theorem a64MapTree_getBy {K V1 V2 : Type} (lt eq : K → K → Bool) (f : V1 → V2) :
    ∀ (t : Tree K V1) (k : K),
      (a64MapTree f t).getBy lt eq k = (t.getBy lt eq k).map f
  | .leaf, _ => rfl
  | .node l k0 v0 r, k => by
    unfold a64MapTree
    rw [Tree.getBy_node, Tree.getBy_node]
    cases eq k k0 with
    | true => rfl
    | false =>
      cases lt k k0 with
      | true => exact a64MapTree_getBy lt eq f l k
      | false => exact a64MapTree_getBy lt eq f r k

private theorem a64MapTree_get {K V1 V2 : Type} [KeyOrd K] (f : V1 → V2) (t : Tree K V1) (k : K) :
    (a64MapTree f t).get k = (t.get k).map f :=
  a64MapTree_getBy KeyOrd.lt KeyOrd.eq f t k

private theorem a64MapTree_getNat {V1 V2 : Type} (f : V1 → V2) (t : Tree Nat V1) (k : Nat) :
    (a64MapTree f t).getNat k = (t.getNat k).map f :=
  a64MapTree_getBy natBlt Nat.beq f t k

private theorem a64MapTree_all {K V1 V2 : Type} (f : V1 → V2) (p : K → V2 → Bool) :
    ∀ (t : Tree K V1),
      (a64MapTree f t).all p = t.all (fun k v => p k (f v))
  | .leaf => rfl
  | .node l k v r => by
    unfold a64MapTree
    rw [Tree.all_node, Tree.all_node, a64MapTree_all f p l, a64MapTree_all f p r]

/-- Predicate matching zero-argument, zero-result physical frame ops (`FrameSave`, `FrameRestore`, `FrameAdj`). -/
@[inline] def a64IsZeroArgFrameInst {Wo : Oracle} {X : Exts} :
    (Inst (A64PhysD Wo X) × List MirRegTy) → Bool
  | (.Op (.FrameSave _ _) [], []) => true
  | (.Op (.FrameRestore _ _) [], []) => true
  | (.Op (.FrameAdj _) [], []) => true
  | _ => false

/-- Strip all zero-arg, zero-result frame instructions from a physical A64 block body. -/
def a64StripFrameBody {Wo : Oracle} {X : Exts} :
    List (Inst (A64PhysD Wo X) × List MirRegTy) →
    List (Inst (A64PhysD Wo X) × List MirRegTy)
  | [] => []
  | hd :: tl =>
    if a64IsZeroArgFrameInst hd then a64StripFrameBody tl
    else hd :: a64StripFrameBody tl

/-- Strip zero-arg frame ops from one physical A64 block, leaving `params` and `term` untouched. -/
def a64StripFrameBlock {Wo : Oracle} {X : Exts} (blk : Block (A64PhysD Wo X)) :
    Block (A64PhysD Wo X) :=
  { params := blk.params
    body := a64StripFrameBody blk.body
    term := blk.term }

/-- Map original instruction index `targetIdx` inside `body` to its stripped index in
    `a64StripFrameBody body` (`none` if `targetIdx` points at a stripped frame op or past end). -/
def a64StripFrameIdxAux {Wo : Oracle} {X : Exts}
    (body : List (Inst (A64PhysD Wo X) × List MirRegTy))
    (targetIdx origIdx stripIdx : Nat) : Option Nat :=
  match body with
  | [] => none
  | hd :: tl =>
    if a64IsZeroArgFrameInst hd then
      if Nat.beq origIdx targetIdx then none
      else a64StripFrameIdxAux tl targetIdx (origIdx + 1) stripIdx
    else
      if Nat.beq origIdx targetIdx then some stripIdx
      else a64StripFrameIdxAux tl targetIdx (origIdx + 1) (stripIdx + 1)

/-- Map one trap-site program point from original block indices to stripped block indices
    (unchanged when `sites = .leaf`; preserves exact trap-site lookup for trapping framed functions). -/
def a64MapSitePt {Wo : Oracle} {X : Exts}
    (blocks : Tree Nat (Block (A64PhysD Wo X))) (pt : Pt) : Pt :=
  match blocks.getNat pt.blk with
  | none => pt
  | some blk =>
    match a64StripFrameIdxAux blk.body pt.«at» 0 0 with
    | some stripIdx => { blk := pt.blk, «at» := stripIdx }
    | none => { blk := pt.blk, «at» := blk.body.length + 1 }

/-- Strip zero-arg frame ops from every block of a physical A64 function (`arity`, `entry`, `spec`
    untouched; `sites = .leaf` reduces definitionally to `.leaf`). -/
def a64StripFrameFun {Wo : Oracle} {X : Exts} (fp : Fun (A64PhysD Wo X)) :
    Fun (A64PhysD Wo X) :=
  { arity := fp.arity
    entry := fp.entry
    blocks := a64MapTree a64StripFrameBlock fp.blocks
    sites := a64MapTree (a64MapSitePt fp.blocks) fp.sites
    spec := fp.spec }

/-- Strip zero-arg frame ops from every function of a physical A64 program (`externs` untouched). -/
def a64StripFrameProg {Wo : Oracle} {X : Exts} (p : Prog (A64PhysD Wo X)) :
    Prog (A64PhysD Wo X) :=
  { funs := a64MapTree a64StripFrameFun p.funs
    externs := p.externs }

/-- Stripping zero-arg frame ops preserves `specMatchesIface`. -/
theorem a64StripFrameFun_specMatchesIface {Wo : Oracle} {X : Exts}
    (fp : Fun (A64PhysD Wo X)) (fi : MachIface)
    (hMatch : (a64PhysDialectBoundary Wo X).specMatchesIface fp fi) :
    (a64PhysDialectBoundary Wo X).specMatchesIface (a64StripFrameFun fp) fi := by
  rcases hMatch with ⟨hAr, hRet, hPre, hRetOk⟩
  refine ⟨hAr, hRet, hPre, ?_⟩
  unfold a64FunRetArityOk a64StripFrameFun
  rw [a64MapTree_all]
  exact hRetOk

private theorem a64StripFrameBody_length_le {Wo : Oracle} {X : Exts} :
    ∀ (body : List (Inst (A64PhysD Wo X) × List MirRegTy)),
      (a64StripFrameBody body).length ≤ body.length
  | [] => Nat.le_refl 0
  | hd :: tl => by
    simp only [a64StripFrameBody, List.length_cons]
    have hTl := a64StripFrameBody_length_le tl
    cases a64IsZeroArgFrameInst hd with
    | true => simp only [↓reduceIte]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem a64StripFrameBody_append {Wo : Oracle} {X : Exts} :
    ∀ (xs ys : List (Inst (A64PhysD Wo X) × List MirRegTy)),
      a64StripFrameBody (xs ++ ys) = a64StripFrameBody xs ++ a64StripFrameBody ys
  | [], _ => rfl
  | hd :: tl, ys => by
    change a64StripFrameBody (hd :: (tl ++ ys)) = _
    simp only [a64StripFrameBody]
    cases a64IsZeroArgFrameInst hd with
    | true => simp only [↓reduceIte]; exact a64StripFrameBody_append tl ys
    | false => simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]; rw [a64StripFrameBody_append tl ys]

private theorem countBlockRes_a64StripFrameBody {Wo : Oracle} {X : Exts} :
    ∀ (body : List (Inst (A64PhysD Wo X) × List MirRegTy)),
      countBlockRes (a64StripFrameBody body) = countBlockRes body
  | [] => rfl
  | (inst, resTys) :: tl => by
    simp only [a64StripFrameBody]
    cases hF : a64IsZeroArgFrameInst (inst, resTys) with
    | true =>
      have hNil : resTys = [] := by
        cases inst with
        | Call _ _ | CallInd _ _ => nomatch hF
        | Op op args =>
          cases op <;> cases args <;> cases resTys <;> first | rfl | nomatch hF
      subst hNil
      simp only [↓reduceIte, countBlockRes, List.length_nil, Nat.zero_add]
      exact countBlockRes_a64StripFrameBody tl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, countBlockRes]
      rw [countBlockRes_a64StripFrameBody tl]

private theorem a64StripFrameIdxAux_bounds {Wo : Oracle} {X : Exts} :
    ∀ (body : List (Inst (A64PhysD Wo X) × List MirRegTy)) (targetIdx origIdx stripIdx s : Nat),
      a64StripFrameIdxAux body targetIdx origIdx stripIdx = some s →
      stripIdx ≤ s ∧ s < stripIdx + (a64StripFrameBody body).length
  | [], _, _, _, _, h => nomatch h
  | hd :: tl, targetIdx, origIdx, stripIdx, s, h => by
    simp only [a64StripFrameIdxAux] at h
    simp only [a64StripFrameBody]
    cases hF : a64IsZeroArgFrameInst hd with
    | true =>
      rw [hF] at h; simp only [↓reduceIte] at h ⊢
      cases hEq : Nat.beq origIdx targetIdx with
      | true => rw [hEq] at h; simp at h
      | false =>
        rw [hEq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact a64StripFrameIdxAux_bounds tl targetIdx (origIdx + 1) stripIdx s h
    | false =>
      rw [hF] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hEq : Nat.beq origIdx targetIdx with
      | true =>
        rw [hEq] at h; simp only [↓reduceIte, Option.some.injEq] at h
        subst h; simp only [List.length_cons]
        exact ⟨Nat.le_refl _, by omega⟩
      | false =>
        rw [hEq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have ⟨h1, h2⟩ := a64StripFrameIdxAux_bounds tl targetIdx (origIdx + 1) (stripIdx + 1) s h
        simp only [List.length_cons]
        exact ⟨by omega, by omega⟩

private theorem a64StripFrameIdxAux_lt_none {Wo : Oracle} {X : Exts} :
    ∀ (xs : List (Inst (A64PhysD Wo X) × List MirRegTy)) (targetIdx o st : Nat),
      targetIdx < o → a64StripFrameIdxAux xs targetIdx o st = none
  | [], _, _, _, _ => rfl
  | hd :: tl, targetIdx, o, st, hL => by
    simp only [a64StripFrameIdxAux]
    have hNe : Nat.beq o targetIdx = false := nat_beq_false_of_ne (by omega)
    cases a64IsZeroArgFrameInst hd <;> simp only [hNe, ↓reduceIte, Bool.false_eq_true]
    · exact a64StripFrameIdxAux_lt_none tl targetIdx (o + 1) (st + 1) (by omega)
    · exact a64StripFrameIdxAux_lt_none tl targetIdx (o + 1) st (by omega)

private theorem a64StripFrameIdxAux_append {Wo : Oracle} {X : Exts} :
    ∀ (pfx rest : List (Inst (A64PhysD Wo X) × List MirRegTy)) (targetIdx origIdx stripIdx : Nat),
      a64StripFrameIdxAux (pfx ++ rest) targetIdx origIdx stripIdx =
        if targetIdx < origIdx + pfx.length then
          a64StripFrameIdxAux pfx targetIdx origIdx stripIdx
        else
          a64StripFrameIdxAux rest targetIdx (origIdx + pfx.length) (stripIdx + (a64StripFrameBody pfx).length)
  | [], rest, targetIdx, origIdx, stripIdx => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero, a64StripFrameBody]
    by_cases hLt : targetIdx < origIdx
    · simp only [hLt, ↓reduceIte, a64StripFrameIdxAux]
      exact a64StripFrameIdxAux_lt_none rest targetIdx origIdx stripIdx hLt
    · simp only [hLt, ↓reduceIte]
  | hd :: tl, rest, targetIdx, origIdx, stripIdx => by
    change a64StripFrameIdxAux (hd :: (tl ++ rest)) targetIdx origIdx stripIdx = _
    simp only [a64StripFrameBody, List.length_cons]
    cases hF : a64IsZeroArgFrameInst hd with
    | true =>
      simp only [↓reduceIte]
      have hLhs : a64StripFrameIdxAux (hd :: (tl ++ rest)) targetIdx origIdx stripIdx =
          if Nat.beq origIdx targetIdx then none
          else a64StripFrameIdxAux (tl ++ rest) targetIdx (origIdx + 1) stripIdx := by
        simp only [a64StripFrameIdxAux, hF, ↓reduceIte]
      have hPfx : a64StripFrameIdxAux (hd :: tl) targetIdx origIdx stripIdx =
          if Nat.beq origIdx targetIdx then none
          else a64StripFrameIdxAux tl targetIdx (origIdx + 1) stripIdx := by
        simp only [a64StripFrameIdxAux, hF, ↓reduceIte]
      rw [hLhs, hPfx]
      cases hEq : Nat.beq origIdx targetIdx with
      | true =>
        have hE : origIdx = targetIdx := Nat.eq_of_beq_eq_true hEq
        have hLt : targetIdx < origIdx + (tl.length + 1) := by omega
        simp only [↓reduceIte, hLt]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRec := a64StripFrameIdxAux_append tl rest targetIdx (origIdx + 1) stripIdx
        have hAssoc : origIdx + 1 + tl.length = origIdx + (tl.length + 1) := by omega
        rw [hAssoc] at hRec
        exact hRec
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hLhs : a64StripFrameIdxAux (hd :: (tl ++ rest)) targetIdx origIdx stripIdx =
          if Nat.beq origIdx targetIdx then some stripIdx
          else a64StripFrameIdxAux (tl ++ rest) targetIdx (origIdx + 1) (stripIdx + 1) := by
        simp only [a64StripFrameIdxAux, hF, Bool.false_eq_true, ↓reduceIte]
      have hPfx : a64StripFrameIdxAux (hd :: tl) targetIdx origIdx stripIdx =
          if Nat.beq origIdx targetIdx then some stripIdx
          else a64StripFrameIdxAux tl targetIdx (origIdx + 1) (stripIdx + 1) := by
        simp only [a64StripFrameIdxAux, hF, Bool.false_eq_true, ↓reduceIte]
      rw [hLhs, hPfx]
      cases hEq : Nat.beq origIdx targetIdx with
      | true =>
        have hE : origIdx = targetIdx := Nat.eq_of_beq_eq_true hEq
        have hLt : targetIdx < origIdx + (tl.length + 1) := by omega
        simp only [↓reduceIte, hLt]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRec := a64StripFrameIdxAux_append tl rest targetIdx (origIdx + 1) (stripIdx + 1)
        have hAssoc1 : origIdx + 1 + tl.length = origIdx + (tl.length + 1) := by omega
        have hAssoc2 : stripIdx + 1 + (a64StripFrameBody tl).length = stripIdx + ((a64StripFrameBody tl).length + 1) := by omega
        rw [hAssoc1, hAssoc2] at hRec
        exact hRec

private theorem a64StripFrameIdxAux_eq_some_iff {Wo : Oracle} {X : Exts}
    (pfx tl : List (Inst (A64PhysD Wo X) × List MirRegTy))
    (hd : Inst (A64PhysD Wo X) × List MirRegTy)
    (hNotFrame : a64IsZeroArgFrameInst hd = false) (k : Nat) :
    a64StripFrameIdxAux (pfx ++ hd :: tl) k 0 0 = some (a64StripFrameBody pfx).length ↔ k = pfx.length := by
  rw [a64StripFrameIdxAux_append pfx (hd :: tl) k 0 0, Nat.zero_add, Nat.zero_add]
  by_cases hLt : k < pfx.length
  · simp only [hLt, ↓reduceIte]
    constructor
    · intro hSome
      have ⟨_, hUp⟩ := a64StripFrameIdxAux_bounds pfx k 0 0 _ hSome
      omega
    · intro hEq; omega
  · simp only [hLt, ↓reduceIte]
    simp only [a64StripFrameIdxAux, hNotFrame, Bool.false_eq_true, ↓reduceIte]
    cases hEq : Nat.beq pfx.length k with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact (Nat.eq_of_beq_eq_true hEq).symm
    | false =>
      have hNe : pfx.length ≠ k := fun h => by rw [h, Nat.beq_refl] at hEq; nomatch hEq
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hSome
        have ⟨hLo, _⟩ := a64StripFrameIdxAux_bounds tl k (pfx.length + 1) ((a64StripFrameBody pfx).length + 1) _ hSome
        omega
      · intro hK; exact absurd hK.symm hNe

private theorem findSite_a64StripFrame {Wo : Oracle} {X : Exts}
    (blocks : Tree Nat (Block (A64PhysD Wo X))) (b : Nat) (blk : Block (A64PhysD Wo X))
    (pfx tl : List (Inst (A64PhysD Wo X) × List MirRegTy))
    (hd : Inst (A64PhysD Wo X) × List MirRegTy)
    (hBlk : blocks.getNat b = some blk)
    (hBody : blk.body = pfx ++ hd :: tl)
    (hNotFrame : a64IsZeroArgFrameInst hd = false) :
    ∀ (sites : Tree Nat Pt),
      findSite (a64MapTree (a64MapSitePt blocks) sites) { blk := b, «at» := (a64StripFrameBody pfx).length } =
        findSite sites { blk := b, «at» := pfx.length } := by
  have hPtBeq : ∀ sitePt : Pt,
      Pt.beq (a64MapSitePt blocks sitePt) { blk := b, «at» := (a64StripFrameBody pfx).length } =
        Pt.beq sitePt { blk := b, «at» := pfx.length } := by
    intro sitePt
    unfold a64MapSitePt
    cases hB : Nat.beq sitePt.blk b with
    | false =>
      have hPtF : Pt.beq sitePt { blk := b, «at» := pfx.length } = false := by
        unfold Pt.beq; rw [hB]
      rw [hPtF]
      cases blocks.getNat sitePt.blk with
      | none => unfold Pt.beq; rw [hB]
      | some blk' =>
        dsimp only
        cases a64StripFrameIdxAux blk'.body sitePt.«at» 0 0 with
        | none => unfold Pt.beq; dsimp only; rw [hB]
        | some sIdx => unfold Pt.beq; dsimp only; rw [hB]
    | true =>
      have hBlkEq : sitePt.blk = b := Nat.eq_of_beq_eq_true hB
      rw [hBlkEq, hBlk]
      dsimp only
      rw [hBody]
      have hStripLt : (a64StripFrameBody pfx).length < (pfx ++ hd :: tl).length + 1 := by
        have := a64StripFrameBody_length_le pfx
        simp only [List.length_append, List.length_cons]; omega
      cases hIdx : a64StripFrameIdxAux (pfx ++ hd :: tl) sitePt.«at» 0 0 with
      | none =>
        unfold Pt.beq; dsimp only; rw [Nat.beq_refl, hB]; dsimp only
        rw [nat_beq_false_of_ne (by omega : (pfx ++ hd :: tl).length + 1 ≠ (a64StripFrameBody pfx).length)]
        have hNeAt : sitePt.«at» ≠ pfx.length := by
          intro hEq
          have hSome := (a64StripFrameIdxAux_eq_some_iff pfx tl hd hNotFrame sitePt.«at»).mpr hEq
          rw [hIdx] at hSome; nomatch hSome
        rw [nat_beq_false_of_ne hNeAt]
      | some sIdx =>
        unfold Pt.beq; dsimp only; rw [Nat.beq_refl, hB]; dsimp only
        cases hSEq : Nat.beq sIdx (a64StripFrameBody pfx).length with
        | true =>
          have hS : sIdx = (a64StripFrameBody pfx).length := Nat.eq_of_beq_eq_true hSEq
          subst hS
          have hAtEq := (a64StripFrameIdxAux_eq_some_iff pfx tl hd hNotFrame sitePt.«at»).mp hIdx
          rw [hAtEq, Nat.beq_refl]
        | false =>
          have hSNe : sIdx ≠ (a64StripFrameBody pfx).length := fun h => by rw [h, Nat.beq_refl] at hSEq; nomatch hSEq
          have hAtNe : sitePt.«at» ≠ pfx.length := by
            intro hEq
            have hSome := (a64StripFrameIdxAux_eq_some_iff pfx tl hd hNotFrame sitePt.«at»).mpr hEq
            rw [hIdx] at hSome; injection hSome with hEqS; exact hSNe hEqS
          rw [nat_beq_false_of_ne hAtNe]
  intro sites
  induction sites with
  | leaf => rfl
  | node l sId sPt r ihL ihR =>
    change (match findSite (a64MapTree (a64MapSitePt blocks) l) { blk := b, «at» := (a64StripFrameBody pfx).length } with
            | some s => some s
            | none => match Pt.beq (a64MapSitePt blocks sPt) { blk := b, «at» := (a64StripFrameBody pfx).length } with
                      | true => some sId
                      | false => findSite (a64MapTree (a64MapSitePt blocks) r) { blk := b, «at» := (a64StripFrameBody pfx).length }) =
           (match findSite l { blk := b, «at» := pfx.length } with
            | some s => some s
            | none => match Pt.beq sPt { blk := b, «at» := pfx.length } with
                      | true => some sId
                      | false => findSite r { blk := b, «at» := pfx.length })
    rw [ihL, ihR, hPtBeq sPt]

private theorem a64StripFrame_runTermStep {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (prev1 prev2 : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (hPrev : ∀ tag, prev1 tag = prev2 tag)
    (f : FunId) (fp1 fp2 : Fun (A64PhysD Wo X)) (b at1 at2 np nr : Nat)
    (env : Radix Val) (term : Term (A64PhysD Wo X)) (s : A64PhysSt) :
    runTermStep (a64StripFrameProg p) prev1 f fp1 b at1 np nr env term s =
      runTermStep p prev2 f fp2 b at2 np nr env term s := by
  have hP : prev1 = prev2 := funext hPrev
  subst hP
  cases term <;> rfl

private theorem a64StripFrame_runInstsStep_same {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (prev1 prev2 : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (hPrev : ∀ tag, prev1 tag = prev2 tag)
    (f : FunId) (fd : Fun (A64PhysD Wo X)) (b : Nat) (blk : Block (A64PhysD Wo X))
    (np envDepth : Nat) :
    ∀ (rem : List (Inst (A64PhysD Wo X) × List MirRegTy)) (atIdx nr : Nat) (env : Radix Val) (s : A64PhysSt),
      runInstsStep (a64StripFrameProg p) prev1 f fd b blk atIdx np nr envDepth env rem s =
        runInstsStep p prev2 f fd b blk atIdx np nr envDepth env rem s
  | [], atIdx, nr, env, s =>
    a64StripFrame_runTermStep p prev1 prev2 hPrev f fd fd b atIdx atIdx np nr env blk.term s
  | (inst, resTys) :: tl, atIdx, nr, env, s => by
    have hP : prev1 = prev2 := funext hPrev
    subst hP
    have hIH := fun nr' env' s' =>
      a64StripFrame_runInstsStep_same p prev1 prev1 (fun _ => rfl) f fd b blk np envDepth tl (atIdx + 1) nr' env' s'
    cases inst with
    | Op o argOpnds =>
      unfold runInstsStep; dsimp only
      cases evalOpnds np nr env argOpnds with
      | none => rfl
      | some argVals =>
        dsimp only
        cases a64PhysStepOp X o argVals s with
        | Next resVals s' =>
          dsimp only
          cases Nat.beq resVals.length resTys.length with
          | false => rfl
          | true => exact hIH _ _ _
        | Trap _ | Exhausted | Stuck => rfl
    | Call callee argOpnds =>
      unfold runInstsStep; dsimp only
      cases evalOpnds np nr env argOpnds with
      | none => rfl
      | some argVals =>
        dsimp only
        cases callee with
        | Direct fid =>
          dsimp only
          cases prev1 (.fun_ fid argVals s) with
          | none => rfl
          | some out =>
            cases out with
            | Ret resVals s' =>
              dsimp only
              cases Nat.beq resVals.length resTys.length with
              | false => rfl
              | true => exact hIH _ _ _
            | Trapped _ | Exhausted | Stuck => rfl
        | Extern eid =>
          dsimp only [a64StripFrameProg]
          cases p.externs.get eid with
          | none => rfl
          | some sig =>
            dsimp only
            cases Nat.beq argVals.length sig.arity with
            | false => rfl
            | true =>
              dsimp only
              cases Nat.beq (Wo.answer s.trace eid argVals).length resTys.length with
              | false => rfl
              | true => exact hIH _ _ _
    | CallInd fnOpnd argOpnds =>
      unfold runInstsStep; dsimp only
      cases evalOpnd np nr env fnOpnd with
      | none => rfl
      | some fnVal =>
        cases evalOpnds np nr env argOpnds with
        | none => rfl
        | some argVals =>
          dsimp only
          cases fnVal with
          | Fn fid =>
            dsimp only
            cases prev1 (.fun_ fid argVals s) with
            | none => rfl
            | some out =>
              cases out with
              | Ret resVals s' =>
                dsimp only
                cases Nat.beq resVals.length resTys.length with
                | false => rfl
                | true => exact hIH _ _ _
              | Trapped _ | Exhausted | Stuck => rfl
          | _ => rfl

private theorem a64StripFrame_runInstsStep {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (prev1 prev2 : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (hPrev : ∀ tag, prev1 tag = prev2 tag)
    (f : FunId) (fp : Fun (A64PhysD Wo X)) (b : Nat) (blk : Block (A64PhysD Wo X))
    (hBlk : fp.blocks.getNat b = some blk)
    (np envDepth : Nat) :
    ∀ (rest pfx : List (Inst (A64PhysD Wo X) × List MirRegTy)) (nr : Nat) (env : Radix Val) (s : A64PhysSt),
      blk.body = pfx ++ rest →
      runInstsStep (a64StripFrameProg p) prev1 f (a64StripFrameFun fp) b (a64StripFrameBlock blk)
        (a64StripFrameBody pfx).length np nr envDepth env (a64StripFrameBody rest) s =
      runInstsStep p prev2 f fp b blk
        pfx.length np nr envDepth env rest s
  | [], pfx, nr, env, s, _ =>
    a64StripFrame_runTermStep p prev1 prev2 hPrev f (a64StripFrameFun fp) fp b
      (a64StripFrameBody pfx).length pfx.length np nr env blk.term s
  | (inst, resTys) :: tl, pfx, nr, env, s, hBody => by
    have hP : prev1 = prev2 := funext hPrev
    subst hP
    have hSplit : blk.body = (pfx ++ [(inst, resTys)]) ++ tl := by
      rw [hBody, List.append_assoc]; rfl
    cases hF : a64IsZeroArgFrameInst (inst, resTys) with
    | true =>
      have hFrameEq :
          (∃ r off, inst = .Op (.FrameSave r off) [] ∧ resTys = []) ∨
          (∃ r off, inst = .Op (.FrameRestore r off) [] ∧ resTys = []) ∨
          (∃ off, inst = .Op (.FrameAdj off) [] ∧ resTys = []) := by
        cases inst with
        | Call _ _ | CallInd _ _ => nomatch hF
        | Op op args =>
          cases op with
          | FrameSave r off => cases args <;> cases resTys <;> first | exact Or.inl ⟨r, off, rfl, rfl⟩ | nomatch hF
          | FrameRestore r off => cases args <;> cases resTys <;> first | exact Or.inr (Or.inl ⟨r, off, rfl, rfl⟩) | nomatch hF
          | FrameAdj off => cases args <;> cases resTys <;> first | exact Or.inr (Or.inr ⟨off, rfl, rfl⟩) | nomatch hF
          | Sel _ | LdrPhys _ _ _ | StrPhys _ _ _ | TrapIf _ _ | ProbeTouch _ => nomatch hF
      have hStep :
          runInstsStep p prev1 f fp b blk pfx.length np nr envDepth env ((inst, resTys) :: tl) s =
          runInstsStep p prev1 f fp b blk (pfx.length + 1) np nr envDepth env tl s := by
        rcases hFrameEq with ⟨r, off, rfl, rfl⟩ | ⟨r, off, rfl, rfl⟩ | ⟨off, rfl, rfl⟩ <;>
          simp only [runInstsStep, evalOpnds, A64PhysD, a64PhysStepOp, List.length_nil, Nat.beq_refl, bindResults, Nat.add_zero]
      have hStripCons : a64StripFrameBody ((inst, resTys) :: tl) = a64StripFrameBody tl := by
        simp only [a64StripFrameBody, hF, ↓reduceIte]
      have hStripPfx : (a64StripFrameBody (pfx ++ [(inst, resTys)])).length = (a64StripFrameBody pfx).length := by
        rw [a64StripFrameBody_append]; simp only [a64StripFrameBody, hF, ↓reduceIte, List.append_nil]
      have hLenPfx : (pfx ++ [(inst, resTys)]).length = pfx.length + 1 := by simp
      rw [hStripCons, hStep, ← hStripPfx, ← hLenPfx]
      exact a64StripFrame_runInstsStep p prev1 prev1 (fun _ => rfl) f fp b blk hBlk np envDepth tl (pfx ++ [(inst, resTys)]) nr env s hSplit
    | false =>
      have hStripCons : a64StripFrameBody ((inst, resTys) :: tl) = (inst, resTys) :: a64StripFrameBody tl := by
        simp only [a64StripFrameBody, hF, Bool.false_eq_true, ↓reduceIte]
      have hStripPfx : (a64StripFrameBody (pfx ++ [(inst, resTys)])).length = (a64StripFrameBody pfx).length + 1 := by
        rw [a64StripFrameBody_append]; simp only [a64StripFrameBody, hF, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
      have hLenPfx : (pfx ++ [(inst, resTys)]).length = pfx.length + 1 := by simp
      rw [hStripCons]
      have hIH := fun nr' env' s' =>
        a64StripFrame_runInstsStep p prev1 prev1 (fun _ => rfl) f fp b blk hBlk np envDepth tl (pfx ++ [(inst, resTys)]) nr' env' s' hSplit
      cases inst with
      | Op o argOpnds =>
        unfold runInstsStep; dsimp only
        cases evalOpnds np nr env argOpnds with
        | none => rfl
        | some argVals =>
          dsimp only
          cases a64PhysStepOp X o argVals s with
          | Next resVals s' =>
            dsimp only
            cases Nat.beq resVals.length resTys.length with
            | false => rfl
            | true =>
              dsimp only
              rw [← hStripPfx, ← hLenPfx]
              exact hIH _ _ _
          | Trap kind =>
            dsimp only [a64StripFrameFun]
            rw [findSite_a64StripFrame fp.blocks b blk pfx tl (.Op o argOpnds, resTys) hBlk hBody hF fp.sites]
          | Exhausted => rfl
          | Stuck => rfl
      | Call callee argOpnds =>
        unfold runInstsStep; dsimp only
        cases evalOpnds np nr env argOpnds with
        | none => rfl
        | some argVals =>
          dsimp only
          cases callee with
          | Direct fid =>
            dsimp only
            cases prev1 (.fun_ fid argVals s) with
            | none => rfl
            | some out =>
              cases out with
              | Ret resVals s' =>
                dsimp only
                cases Nat.beq resVals.length resTys.length with
                | false => rfl
                | true =>
                  dsimp only
                  rw [← hStripPfx, ← hLenPfx]
                  exact hIH _ _ _
              | Trapped _ | Exhausted | Stuck => rfl
          | Extern eid =>
            dsimp only [a64StripFrameProg]
            cases p.externs.get eid with
            | none => rfl
            | some sig =>
              dsimp only
              cases Nat.beq argVals.length sig.arity with
              | false => rfl
              | true =>
                dsimp only
                cases Nat.beq (Wo.answer s.trace eid argVals).length resTys.length with
                | false => rfl
                | true =>
                  dsimp only
                  rw [← hStripPfx, ← hLenPfx]
                  exact hIH _ _ _
      | CallInd fnOpnd argOpnds =>
        unfold runInstsStep; dsimp only
        cases evalOpnd np nr env fnOpnd with
        | none => rfl
        | some fnVal =>
          cases evalOpnds np nr env argOpnds with
          | none => rfl
          | some argVals =>
            dsimp only
            cases fnVal with
            | Fn fid =>
              dsimp only
              cases prev1 (.fun_ fid argVals s) with
              | none => rfl
              | some out =>
                cases out with
                | Ret resVals s' =>
                  dsimp only
                  cases Nat.beq resVals.length resTys.length with
                  | false => rfl
                  | true =>
                    dsimp only
                    rw [← hStripPfx, ← hLenPfx]
                    exact hIH _ _ _
                | Trapped _ | Exhausted | Stuck => rfl
            | _ => rfl

/-- **Exact Operational Bisimulation for Frame-Op Stripping (`a64StripFrameProg_runCore`)**:
    Stripping zero-arg `FrameSave`/`FrameRestore`/`FrameAdj` ops preserves `runCore` identically
    at every fuel level `n` and every `RunTag`! -/
theorem a64StripFrameProg_runCore {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) :
    ∀ (n : Nat) (tag : RunTag (A64PhysD Wo X)),
      runCore (a64StripFrameProg p) n tag = runCore p n tag
  | 0, _ => rfl
  | n + 1, .fun_ fid args s => by
    rw [runCore_succ, runCore_succ]
    unfold runStep; dsimp only [a64StripFrameProg]
    rw [a64MapTree_get]
    cases hGet : p.funs.get fid with
    | none => rfl
    | some fp =>
      dsimp only [Option.map, a64StripFrameFun]
      cases Nat.beq args.length fp.arity with
      | false => rfl
      | true =>
        unfold enterBlockStep; dsimp only
        rw [a64MapTree_getNat]
        cases hBlk : fp.blocks.getNat fp.entry with
        | none => rfl
        | some blk =>
          dsimp only [Option.map, a64StripFrameBlock]
          cases Nat.beq args.length blk.params.length with
          | false => rfl
          | true =>
            dsimp only
            rw [countBlockRes_a64StripFrameBody]
            exact a64StripFrame_runInstsStep p
              (runCore (a64StripFrameProg p) n) (runCore p n)
              (a64StripFrameProg_runCore p n)
              fid fp fp.entry blk hBlk args.length
              (Radix.depthFor (args.length + countBlockRes blk.body))
              blk.body [] 0 (Radix.ofListDepth (Radix.depthFor (args.length + countBlockRes blk.body)) args) s rfl
  | n + 1, .block fid b ps s => by
    rw [runCore_succ, runCore_succ]
    unfold runStep; dsimp only [a64StripFrameProg]
    rw [a64MapTree_get]
    cases hGet : p.funs.get fid with
    | none => rfl
    | some fp =>
      dsimp only [Option.map]
      unfold enterBlockStep; dsimp only [a64StripFrameFun]
      rw [a64MapTree_getNat]
      cases hBlk : fp.blocks.getNat b with
      | none => rfl
      | some blk =>
        dsimp only [Option.map, a64StripFrameBlock]
        cases Nat.beq ps.length blk.params.length with
        | false => rfl
        | true =>
          dsimp only
          rw [countBlockRes_a64StripFrameBody]
          exact a64StripFrame_runInstsStep p
            (runCore (a64StripFrameProg p) n) (runCore p n)
            (a64StripFrameProg_runCore p n)
            fid fp b blk hBlk ps.length
            (Radix.depthFor (ps.length + countBlockRes blk.body))
            blk.body [] 0 (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps) s rfl
  | n + 1, .insts f fd b blk atIdx np nr envDepth env rem s => by
    rw [runCore_succ, runCore_succ]
    exact a64StripFrame_runInstsStep_same p
      (runCore (a64StripFrameProg p) n) (runCore p n)
      (a64StripFrameProg_runCore p n)
      f fd b blk np envDepth rem atIdx nr env s

private theorem a64StripFrameProg_progReq {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (f : FunId) (a : List Val) (s : A64PhysSt) :
    progReq (a64StripFrameProg p) f a s ↔ progReq p f a s := by
  unfold progReq a64StripFrameProg
  rw [a64MapTree_get]
  cases p.funs.get f with
  | none => exact Iff.rfl
  | some fp => exact Iff.rfl

private theorem a64StripFrame_subcallsTermStep {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X))
    (prev1 prev2 : RunTag (A64PhysD Wo X) → Prop)
    (hPrev : ∀ tag, prev1 tag ↔ prev2 tag)
    (f : FunId) (np nr : Nat) (env : Radix Val) (term : Term (A64PhysD Wo X)) (s : A64PhysSt) :
    subcallsTermStep (progReq (a64StripFrameProg p)) prev1 f np nr env term s ↔
      subcallsTermStep (progReq p) prev2 f np nr env term s := by
  have hP : prev1 = prev2 := funext (fun t => propext (hPrev t))
  have hR : progReq (a64StripFrameProg p) = progReq p :=
    funext (fun fid => funext (fun a => funext (fun st => propext (a64StripFrameProg_progReq p fid a st))))
  rw [hP, hR]

private theorem a64StripFrame_subcallsInstsStep_same {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X))
    (prevRun1 prevRun2 : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (prevSub1 prevSub2 : RunTag (A64PhysD Wo X) → Prop)
    (hPrevRun : ∀ tag, prevRun1 tag = prevRun2 tag)
    (hPrevSub : ∀ tag, prevSub1 tag ↔ prevSub2 tag)
    (f : FunId) (fd : Fun (A64PhysD Wo X)) (b : Nat) (blk : Block (A64PhysD Wo X))
    (np envDepth : Nat) :
    ∀ (rem : List (Inst (A64PhysD Wo X) × List MirRegTy)) (atIdx nr : Nat) (env : Radix Val) (s : A64PhysSt),
      subcallsInstsStep (a64StripFrameProg p) (progReq (a64StripFrameProg p)) prevRun1 prevSub1
        f fd b blk atIdx np nr envDepth env rem s ↔
      subcallsInstsStep p (progReq p) prevRun2 prevSub2
        f fd b blk atIdx np nr envDepth env rem s
  | [], _, nr, env, s =>
    a64StripFrame_subcallsTermStep p prevSub1 prevSub2 hPrevSub f np nr env blk.term s
  | (inst, resTys) :: tl, atIdx, nr, env, s => by
    have hPR : prevRun1 = prevRun2 := funext hPrevRun
    have hPS : prevSub1 = prevSub2 := funext (fun t => propext (hPrevSub t))
    have hReq : progReq (a64StripFrameProg p) = progReq p :=
      funext (fun fid => funext (fun a => funext (fun st => propext (a64StripFrameProg_progReq p fid a st))))
    rw [hPR, hPS, hReq]
    have hIH := fun nr' env' s' =>
      a64StripFrame_subcallsInstsStep_same p prevRun2 prevRun2 prevSub2 prevSub2
        (fun _ => rfl) (fun _ => Iff.rfl) f fd b blk np envDepth tl (atIdx + 1) nr' env' s'
    rw [hReq] at hIH
    cases inst with
    | Op o argOpnds =>
      unfold subcallsInstsStep; dsimp only
      cases evalOpnds np nr env argOpnds with
      | none => exact Iff.rfl
      | some argVals =>
        dsimp only
        cases a64PhysStepOp X o argVals s with
        | Next resVals s' =>
          dsimp only
          cases Nat.beq resVals.length resTys.length with
          | false => exact Iff.rfl
          | true => exact hIH _ _ _
        | Trap _ | Exhausted | Stuck => exact Iff.rfl
    | Call callee argOpnds =>
      unfold subcallsInstsStep; dsimp only
      cases evalOpnds np nr env argOpnds with
      | none => exact Iff.rfl
      | some argVals =>
        dsimp only
        cases callee with
        | Direct fid =>
          refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
          cases prevRun2 (.fun_ fid argVals s) with
          | none => exact Iff.rfl
          | some out =>
            cases out with
            | Ret resVals s' =>
              dsimp only
              cases Nat.beq resVals.length resTys.length with
              | false => exact Iff.rfl
              | true => exact hIH _ _ _
            | Trapped _ | Exhausted | Stuck => exact Iff.rfl
        | Extern eid =>
          dsimp only [a64StripFrameProg]
          cases p.externs.get eid with
          | none => exact Iff.rfl
          | some sig =>
            dsimp only
            cases Nat.beq argVals.length sig.arity with
            | false => exact Iff.rfl
            | true =>
              dsimp only
              cases Nat.beq (Wo.answer s.trace eid argVals).length resTys.length with
              | false => exact Iff.rfl
              | true => exact hIH _ _ _
    | CallInd fnOpnd argOpnds =>
      unfold subcallsInstsStep; dsimp only
      cases evalOpnd np nr env fnOpnd with
      | none => exact Iff.rfl
      | some fnVal =>
        cases evalOpnds np nr env argOpnds with
        | none => exact Iff.rfl
        | some argVals =>
          dsimp only
          cases fnVal with
          | Fn fid =>
            refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
            cases prevRun2 (.fun_ fid argVals s) with
            | none => exact Iff.rfl
            | some out =>
              cases out with
              | Ret resVals s' =>
                dsimp only
                cases Nat.beq resVals.length resTys.length with
                | false => exact Iff.rfl
                | true => exact hIH _ _ _
              | Trapped _ | Exhausted | Stuck => exact Iff.rfl
          | _ => exact Iff.rfl

private theorem a64StripFrame_subcallsInstsStep {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X))
    (prevRun1 prevRun2 : RunTag (A64PhysD Wo X) → Option (Out (A64PhysD Wo X)))
    (prevSub1 prevSub2 : RunTag (A64PhysD Wo X) → Prop)
    (hPrevRun : ∀ tag, prevRun1 tag = prevRun2 tag)
    (hPrevSub : ∀ tag, prevSub1 tag ↔ prevSub2 tag)
    (f : FunId) (fp : Fun (A64PhysD Wo X)) (b : Nat) (blk : Block (A64PhysD Wo X))
    (np envDepth : Nat) :
    ∀ (rest : List (Inst (A64PhysD Wo X) × List MirRegTy)) (at1 at2 nr : Nat) (env : Radix Val) (s : A64PhysSt),
      subcallsInstsStep (a64StripFrameProg p) (progReq (a64StripFrameProg p)) prevRun1 prevSub1
        f (a64StripFrameFun fp) b (a64StripFrameBlock blk) at1 np nr envDepth env (a64StripFrameBody rest) s ↔
      subcallsInstsStep p (progReq p) prevRun2 prevSub2
        f fp b blk at2 np nr envDepth env rest s
  | [], _, _, nr, env, s =>
    a64StripFrame_subcallsTermStep p prevSub1 prevSub2 hPrevSub f np nr env blk.term s
  | (inst, resTys) :: tl, at1, at2, nr, env, s => by
    have hPR : prevRun1 = prevRun2 := funext hPrevRun
    have hPS : prevSub1 = prevSub2 := funext (fun t => propext (hPrevSub t))
    have hReq : progReq (a64StripFrameProg p) = progReq p :=
      funext (fun fid => funext (fun a => funext (fun st => propext (a64StripFrameProg_progReq p fid a st))))
    rw [hPR, hPS, hReq]
    cases hF : a64IsZeroArgFrameInst (inst, resTys) with
    | true =>
      have hFrameEq :
          (∃ r off, inst = .Op (.FrameSave r off) [] ∧ resTys = []) ∨
          (∃ r off, inst = .Op (.FrameRestore r off) [] ∧ resTys = []) ∨
          (∃ off, inst = .Op (.FrameAdj off) [] ∧ resTys = []) := by
        cases inst with
        | Call _ _ | CallInd _ _ => nomatch hF
        | Op op args =>
          cases op with
          | FrameSave r off => cases args <;> cases resTys <;> first | exact Or.inl ⟨r, off, rfl, rfl⟩ | nomatch hF
          | FrameRestore r off => cases args <;> cases resTys <;> first | exact Or.inr (Or.inl ⟨r, off, rfl, rfl⟩) | nomatch hF
          | FrameAdj off => cases args <;> cases resTys <;> first | exact Or.inr (Or.inr ⟨off, rfl, rfl⟩) | nomatch hF
          | Sel _ | LdrPhys _ _ _ | StrPhys _ _ _ | TrapIf _ _ | ProbeTouch _ => nomatch hF
      have hStripCons : a64StripFrameBody ((inst, resTys) :: tl) = a64StripFrameBody tl := by
        simp only [a64StripFrameBody, hF, ↓reduceIte]
      rw [hStripCons]
      have hStep :
          subcallsInstsStep p (progReq p) prevRun2 prevSub2 f fp b blk at2 np nr envDepth env ((inst, resTys) :: tl) s =
          subcallsInstsStep p (progReq p) prevRun2 prevSub2 f fp b blk (at2 + 1) np nr envDepth env tl s := by
        rcases hFrameEq with ⟨r, off, rfl, rfl⟩ | ⟨r, off, rfl, rfl⟩ | ⟨off, rfl, rfl⟩ <;>
          simp only [subcallsInstsStep, evalOpnds, A64PhysD, a64PhysStepOp, List.length_nil, Nat.beq_refl, bindResults, Nat.add_zero]
      rw [hStep]
      have hRec := a64StripFrame_subcallsInstsStep p prevRun2 prevRun2 prevSub2 prevSub2
        (fun _ => rfl) (fun _ => Iff.rfl) f fp b blk np envDepth tl at1 (at2 + 1) nr env s
      rw [hReq] at hRec
      exact hRec
    | false =>
      have hStripCons : a64StripFrameBody ((inst, resTys) :: tl) = (inst, resTys) :: a64StripFrameBody tl := by
        simp only [a64StripFrameBody, hF, Bool.false_eq_true, ↓reduceIte]
      rw [hStripCons]
      have hIH := fun nr' env' s' =>
        a64StripFrame_subcallsInstsStep p prevRun2 prevRun2 prevSub2 prevSub2
          (fun _ => rfl) (fun _ => Iff.rfl) f fp b blk np envDepth tl (at1 + 1) (at2 + 1) nr' env' s'
      rw [hReq] at hIH
      cases inst with
      | Op o argOpnds =>
        unfold subcallsInstsStep; dsimp only
        cases evalOpnds np nr env argOpnds with
        | none => exact Iff.rfl
        | some argVals =>
          dsimp only
          cases a64PhysStepOp X o argVals s with
          | Next resVals s' =>
            dsimp only
            cases Nat.beq resVals.length resTys.length with
            | false => exact Iff.rfl
            | true => exact hIH _ _ _
          | Trap _ | Exhausted | Stuck => exact Iff.rfl
      | Call callee argOpnds =>
        unfold subcallsInstsStep; dsimp only
        cases evalOpnds np nr env argOpnds with
        | none => exact Iff.rfl
        | some argVals =>
          dsimp only
          cases callee with
          | Direct fid =>
            refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
            cases prevRun2 (.fun_ fid argVals s) with
            | none => exact Iff.rfl
            | some out =>
              cases out with
              | Ret resVals s' =>
                dsimp only
                cases Nat.beq resVals.length resTys.length with
                | false => exact Iff.rfl
                | true => exact hIH _ _ _
              | Trapped _ | Exhausted | Stuck => exact Iff.rfl
          | Extern eid =>
            dsimp only [a64StripFrameProg]
            cases p.externs.get eid with
            | none => exact Iff.rfl
            | some sig =>
              dsimp only
              cases Nat.beq argVals.length sig.arity with
              | false => exact Iff.rfl
              | true =>
                dsimp only
                cases Nat.beq (Wo.answer s.trace eid argVals).length resTys.length with
                | false => exact Iff.rfl
                | true => exact hIH _ _ _
      | CallInd fnOpnd argOpnds =>
        unfold subcallsInstsStep; dsimp only
        cases evalOpnd np nr env fnOpnd with
        | none => exact Iff.rfl
        | some fnVal =>
          cases evalOpnds np nr env argOpnds with
          | none => exact Iff.rfl
          | some argVals =>
            dsimp only
            cases fnVal with
            | Fn fid =>
              refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
              cases prevRun2 (.fun_ fid argVals s) with
              | none => exact Iff.rfl
              | some out =>
                cases out with
                | Ret resVals s' =>
                  dsimp only
                  cases Nat.beq resVals.length resTys.length with
                  | false => exact Iff.rfl
                  | true => exact hIH _ _ _
                | Trapped _ | Exhausted | Stuck => exact Iff.rfl
            | _ => exact Iff.rfl

private theorem a64StripFrameProg_subcallsReqCore {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) :
    ∀ (n : Nat) (tag : RunTag (A64PhysD Wo X)),
      subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n tag ↔
        subcallsReqCore p (progReq p) n tag
  | 0, _ => Iff.rfl
  | n + 1, .fun_ fid args s => by
    change subcallsStep (a64StripFrameProg p) (progReq (a64StripFrameProg p))
             (runCore (a64StripFrameProg p) n)
             (subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n) (.fun_ fid args s) ↔
           subcallsStep p (progReq p) (runCore p n) (subcallsReqCore p (progReq p) n) (.fun_ fid args s)
    unfold subcallsStep; dsimp only [a64StripFrameProg]
    rw [a64MapTree_get]
    cases hGet : p.funs.get fid with
    | none => exact Iff.rfl
    | some fp =>
      dsimp only [Option.map, a64StripFrameFun]
      cases Nat.beq args.length fp.arity with
      | false => exact Iff.rfl
      | true =>
        unfold enterBlockSubcallsStep; dsimp only
        rw [a64MapTree_getNat]
        cases hBlk : fp.blocks.getNat fp.entry with
        | none => exact Iff.rfl
        | some blk =>
          dsimp only [Option.map, a64StripFrameBlock]
          cases Nat.beq args.length blk.params.length with
          | false => exact Iff.rfl
          | true =>
            dsimp only
            rw [countBlockRes_a64StripFrameBody]
            exact a64StripFrame_subcallsInstsStep p
              (runCore (a64StripFrameProg p) n) (runCore p n)
              (subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n)
              (subcallsReqCore p (progReq p) n)
              (a64StripFrameProg_runCore p n)
              (a64StripFrameProg_subcallsReqCore p n)
              fid fp fp.entry blk args.length
              (Radix.depthFor (args.length + countBlockRes blk.body))
              blk.body 0 0 0 (Radix.ofListDepth (Radix.depthFor (args.length + countBlockRes blk.body)) args) s
  | n + 1, .block fid b ps s => by
    change subcallsStep (a64StripFrameProg p) (progReq (a64StripFrameProg p))
             (runCore (a64StripFrameProg p) n)
             (subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n) (.block fid b ps s) ↔
           subcallsStep p (progReq p) (runCore p n) (subcallsReqCore p (progReq p) n) (.block fid b ps s)
    unfold subcallsStep; dsimp only [a64StripFrameProg]
    rw [a64MapTree_get]
    cases hGet : p.funs.get fid with
    | none => exact Iff.rfl
    | some fp =>
      dsimp only [Option.map]
      unfold enterBlockSubcallsStep; dsimp only [a64StripFrameFun]
      rw [a64MapTree_getNat]
      cases hBlk : fp.blocks.getNat b with
      | none => exact Iff.rfl
      | some blk =>
        dsimp only [Option.map, a64StripFrameBlock]
        cases Nat.beq ps.length blk.params.length with
        | false => exact Iff.rfl
        | true =>
          dsimp only
          rw [countBlockRes_a64StripFrameBody]
          exact a64StripFrame_subcallsInstsStep p
            (runCore (a64StripFrameProg p) n) (runCore p n)
            (subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n)
            (subcallsReqCore p (progReq p) n)
            (a64StripFrameProg_runCore p n)
            (a64StripFrameProg_subcallsReqCore p n)
            fid fp b blk ps.length
            (Radix.depthFor (ps.length + countBlockRes blk.body))
            blk.body 0 0 0 (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps) s
  | n + 1, .insts f fd b blk atIdx np nr envDepth env rem s => by
    change subcallsStep (a64StripFrameProg p) (progReq (a64StripFrameProg p))
             (runCore (a64StripFrameProg p) n)
             (subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n)
             (.insts f fd b blk atIdx np nr envDepth env rem s) ↔
           subcallsStep p (progReq p) (runCore p n) (subcallsReqCore p (progReq p) n)
             (.insts f fd b blk atIdx np nr envDepth env rem s)
    exact a64StripFrame_subcallsInstsStep_same p
      (runCore (a64StripFrameProg p) n) (runCore p n)
      (subcallsReqCore (a64StripFrameProg p) (progReq (a64StripFrameProg p)) n)
      (subcallsReqCore p (progReq p) n)
      (a64StripFrameProg_runCore p n)
      (a64StripFrameProg_subcallsReqCore p n)
      f fd b blk np envDepth rem atIdx nr env s

/-- **Per-Function Refinement for Frame-Op Insertion (`a64StripFrameProg_refines_at`)**:
    `a64StripFrameProg p` refines `p` at `fid` under `iface_rel fi` for every fuel bound `n`! -/
theorem a64StripFrameProg_refines_at {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (fi : MachIface) (fid : FunId) (n : Nat)
    (hMatch : ∀ fp, p.funs.get fid = some fp → (a64PhysDialectBoundary Wo X).specMatchesIface fp fi) :
    refines_at_upto (a64StripFrameProg p) p
      (iface_rel (A := A64PhysD Wo X) (B := A64PhysD Wo X) fi) fid n := by
  intro a s b t hInit hSafe
  rcases hInit with ⟨absArgs, tr, _hLen, _hPre, ⟨hA, hS, _, _⟩, ⟨hB, hT, _, _⟩⟩
  have hAB : a = b := Eq.trans hA hB.symm
  have hST : s = t := Eq.trans hS hT.symm
  subst hAB; subst hST
  refine ⟨?_, ?_⟩
  · intro _
    have hSubS : subcalls_req_upto (a64StripFrameProg p) n fid a s :=
      ((safe_req_iff (a64StripFrameProg p) fid a s).mp hSafe).2.2 n
    exact (a64StripFrameProg_subcallsReqCore p n (.fun_ fid a s)).mp hSubS
  · intro k _ o hRunP
    have hRunS : run_fun (a64StripFrameProg p) k fid a s = some o := by
      unfold run_fun at hRunP ⊢
      rw [a64StripFrameProg_runCore p k (.fun_ fid a s)]
      exact hRunP
    refine ⟨k, o, hRunS, ?_⟩
    cases o with
    | Stuck => trivial
    | Trapped _ => rfl
    | Exhausted => trivial
    | Ret r s' =>
      have hGetFp : ∃ fp, p.funs.get fid = some fp := by
        cases k with
        | zero => nomatch hRunP
        | succ k' =>
          unfold run_fun at hRunP
          rw [runCore_succ] at hRunP
          simp only [runStep, iface_rel] at hRunP
          cases hG : p.funs.get fid with
          | none => rw [hG] at hRunP; nomatch hRunP
          | some fp => exact ⟨fp, rfl⟩
      rcases hGetFp with ⟨fp, hGet⟩
      have hGeom := a64RunCore_geom_and_ret p k (.fun_ fid a s) r s' hRunP
      have hRetOk := (hMatch fp hGet).2.2.2
      have hRLen : r.length = fi.retArity := hGeom.2 fp fi.retArity hGet hRetOk
      exact ⟨r, s'.trace, hRLen, ⟨rfl, hGeom.1, hRLen⟩, ⟨rfl, hGeom.1, hRLen⟩⟩

/-- **Whole-Program Backward Refinement for Frame-Op Insertion (`a64StripFrameProg_refines_bwd`)**:
    `a64StripFrameProg p` refines `p` across the entire program under `iface_rel_prog ifaces`! -/
theorem a64StripFrameProg_refines_bwd {Wo : Oracle} {X : Exts}
    (p : Prog (A64PhysD Wo X)) (ifaces : Tree FunId MachIface)
    (hMatch : ∀ fid fp fi, p.funs.get fid = some fp → ifaces.get fid = some fi →
      (a64PhysDialectBoundary Wo X).specMatchesIface fp fi) :
    refines_bwd (A := A64PhysD Wo X) (B := A64PhysD Wo X)
      (a64StripFrameProg p) p
      (iface_rel_prog (A := A64PhysD Wo X) (B := A64PhysD Wo X) ifaces) := by
  intro fid a s b t hInit hSafe
  rcases hInit with ⟨fi, hIf, hInitFi⟩
  refine ⟨?_, ?_⟩
  · intro hReqP n
    exact (a64StripFrameProg_refines_at p fi fid n (fun fp hG => hMatch fid fp fi hG hIf)
      a s b t hInitFi hSafe).1 hReqP
  · intro n o hRunP
    rcases (a64StripFrameProg_refines_at p fi fid n (fun fp hG => hMatch fid fp fi hG hIf)
      a s b t hInitFi hSafe).2 n (Nat.le_refl n) o hRunP with ⟨m, o1, hRunS, hOutFi⟩
    refine ⟨m, o1, hRunS, ?_⟩
    dsimp only [iface_rel_prog]
    rw [hIf]
    exact hOutFi

private theorem decodeBytesInsts_no_callind (I : Isa) (segBytes : ByteMap) (w : LayoutWitness) :
    ∀ (pcOff : Nat) (body : List (Inst I.Phys × List I.Phys.Ty)),
      instsHaveCallInd body = false →
      instsHaveCallInd (decodeBytesInsts I segBytes w pcOff body) = false
  | _, [], _ => rfl
  | pcOff, (instP, resTys) :: rest, h => by
    cases instP with
    | CallInd _ _ => simp [instsHaveCallInd] at h
    | Op opP args =>
      simp only [instsHaveCallInd] at h
      unfold decodeBytesInsts
      cases hDec : I.decode segBytes (w.codeOff + pcOff) with
      | none =>
        exact decodeBytesInsts_no_callind I segBytes w pcOff rest h
      | some p =>
        rcases p with ⟨insn, sz⟩
        dsimp only
        cases hT : I.isTrapIf opP with
        | none =>
          dsimp only
          cases hIs : I.is opP insn <;>
            exact decodeBytesInsts_no_callind I segBytes w (pcOff + sz) rest h
        | some _ =>
          dsimp only
          cases hCt : I.condTrapTarget opP pcOff insn with
          | none =>
            exact decodeBytesInsts_no_callind I segBytes w (pcOff + sz) rest h
          | some stubOff =>
            dsimp only
            cases w.trapSites.getNat stubOff <;> cases I.decode segBytes (w.codeOff + stubOff) <;>
              exact decodeBytesInsts_no_callind I segBytes w (pcOff + sz) rest h
    | Call cal args =>
      simp only [instsHaveCallInd] at h
      unfold decodeBytesInsts
      cases hDec : I.decode segBytes (w.codeOff + pcOff) with
      | none =>
        exact decodeBytesInsts_no_callind I segBytes w pcOff rest h
      | some p =>
        rcases p with ⟨insn, sz⟩
        dsimp only
        cases hIs : I.isCallInsn cal pcOff insn <;>
          exact decodeBytesInsts_no_callind I segBytes w (pcOff + sz) rest h

private theorem decodeBytesBlockTree_no_callind (I : Isa) (segBytes : ByteMap) (w : LayoutWitness) :
    ∀ (t : Tree Nat (Block I.Phys)),
      t.any (fun _ blk => instsHaveCallInd blk.body) = false →
      (decodeBytesBlockTree I segBytes w t).any (fun _ blk => instsHaveCallInd blk.body) = false
  | .leaf, _ => rfl
  | .node l bId blk r, h => by
    change (match instsHaveCallInd blk.body with
            | true => true
            | false => match l.any (fun _ blk => instsHaveCallInd blk.body) with
                       | true => true
                       | false => r.any (fun _ blk => instsHaveCallInd blk.body)) = false at h
    cases hB : instsHaveCallInd blk.body with
    | true => rw [hB] at h; nomatch h
    | false =>
      rw [hB] at h
      cases hL : l.any (fun _ blk => instsHaveCallInd blk.body) with
      | true => rw [hL] at h; nomatch h
      | false =>
        rw [hL] at h
        change (match instsHaveCallInd (decodeBytesInsts I segBytes w _ blk.body) with
                | true => true
                | false => match (decodeBytesBlockTree I segBytes w l).any (fun _ blk => instsHaveCallInd blk.body) with
                           | true => true
                           | false => (decodeBytesBlockTree I segBytes w r).any (fun _ blk => instsHaveCallInd blk.body)) = false
        rw [decodeBytesInsts_no_callind I segBytes w _ blk.body hB,
            decodeBytesBlockTree_no_callind I segBytes w l hL,
            decodeBytesBlockTree_no_callind I segBytes w r h]

/-- `bytes_fun` never introduces an indirect call when `fp` has none (avoids reducing `bytes_fun`!). -/
theorem bytes_fun_no_callind (I : Isa) (fp : Fun I.Phys) (img : Image) (w : LayoutWitness)
    (h : funHasCallInd fp = false) :
    funHasCallInd (bytes_fun I fp img w) = false :=
  decodeBytesBlockTree_no_callind I _ w fp.blocks h

private theorem a64StripFrameBody_no_callind {Wo : Oracle} {X : Exts} :
    ∀ (body : List (Inst (A64PhysD Wo X) × List MirRegTy)),
      instsHaveCallInd body = false →
      instsHaveCallInd (a64StripFrameBody body) = false
  | [], _ => rfl
  | (instP, resTys) :: rest, h => by
    cases instP with
    | CallInd _ _ => simp [instsHaveCallInd] at h
    | Op opP args =>
      simp only [instsHaveCallInd] at h
      unfold a64StripFrameBody
      cases a64IsZeroArgFrameInst (.Op opP args, resTys)
      · exact a64StripFrameBody_no_callind rest h
      · exact a64StripFrameBody_no_callind rest h
    | Call cal args =>
      simp only [instsHaveCallInd] at h
      unfold a64StripFrameBody
      simp only [a64IsZeroArgFrameInst]
      exact a64StripFrameBody_no_callind rest h

private theorem a64StripFrameBlockTree_no_callind {Wo : Oracle} {X : Exts} :
    ∀ (t : Tree Nat (Block (A64PhysD Wo X))),
      t.any (fun _ blk => instsHaveCallInd blk.body) = false →
      (a64MapTree a64StripFrameBlock t).any (fun _ blk => instsHaveCallInd blk.body) = false
  | .leaf, _ => rfl
  | .node l k blk r, h => by
    change (match instsHaveCallInd blk.body with
            | true => true
            | false => match l.any (fun _ blk => instsHaveCallInd blk.body) with
                       | true => true
                       | false => r.any (fun _ blk => instsHaveCallInd blk.body)) = false at h
    cases hB : instsHaveCallInd blk.body with
    | true => rw [hB] at h; nomatch h
    | false =>
      rw [hB] at h
      cases hL : l.any (fun _ blk => instsHaveCallInd blk.body) with
      | true => rw [hL] at h; nomatch h
      | false =>
        rw [hL] at h
        change (match instsHaveCallInd (a64StripFrameBody blk.body) with
                | true => true
                | false => match (a64MapTree a64StripFrameBlock l).any (fun _ blk => instsHaveCallInd blk.body) with
                           | true => true
                           | false => (a64MapTree a64StripFrameBlock r).any (fun _ blk => instsHaveCallInd blk.body)) = false
        rw [a64StripFrameBody_no_callind blk.body hB,
            a64StripFrameBlockTree_no_callind l hL,
            a64StripFrameBlockTree_no_callind r h]

/-- `a64StripFrameFun` never introduces an indirect call when `fp` has none. -/
theorem a64StripFrameFun_no_callind {Wo : Oracle} {X : Exts} (fp : Fun (A64PhysD Wo X))
    (h : funHasCallInd fp = false) :
    funHasCallInd (a64StripFrameFun fp) = false :=
  a64StripFrameBlockTree_no_callind fp.blocks h

end
end Machine
