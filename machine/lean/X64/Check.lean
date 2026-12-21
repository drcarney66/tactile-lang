/- The certificate checker.

   Per basic block of a Core function: walk the source instructions symbolically,
   giving every computed value a name and recording the trap conditions and the exit
   (`Tail`), then walk the machine bytes and require the same checks, in order, and
   the same exit. A trap condition that has been checked is remembered (`SymSt.facts`):
   an element of a slice may be loaded only after its bounds check. Certificates are
   plain data (block offsets and parameter registers, the frame); the function's own
   parameters have the shapes of their declared types. Everything not recognised
   rejects. -/
import machine.lean.X64.Force
import pcb.lean.Run

namespace X64.Chk
open Pcb X64.Exec

/-- What the machine needs to know about a dialect's operations, literals and types. -/
structure View (D : Dialect) where
  op : D.Op → Option CoreOp
  lit : D.Val → Option (Shape × Nat)
  /-- the shape of a parameter of this declared type, if the checker passes such values -/
  param : D.Spec → D.Ty → Option Shape

inductive Tail where
  /-- Trap with `tc` iff `c` is nonzero, else continue. -/
  | check (c : Sym) (tc : TrapCode) (rest : Tail)
  | jump (to : Nat) (args : List (Shape × Sym))
  | branch (c : Sym) (t : Nat) (ta : List (Shape × Sym)) (f : Nat) (fa : List (Shape × Sym))
  | ret (sh : Shape) (v : Sym)
  | trap (tc : TrapCode)

/-! ## Source side -/

def shOf (w : Bool) : Shape := bif w then .w64 else .w32

def wb? : Pcb.W → Option Bool
  | .W32 => some false
  | .W64 => some true
  | _ => none

def wrapOp? : Bin → Option BinOp
  | .Add => some .add | .Sub => some .sub | .And => some .and_ | .Or => some .or_
  | .Xor => some .xor | _ => none

/-- `false` for checked addition, `true` for checked subtraction. -/
def chkSub? : Bin → Option Bool
  | .Add => some false | .Sub => some true | _ => none

def isSigned : Sg → Bool
  | .S => true
  | .U => false

def ovfOp (isSub signed : Bool) : BinOp :=
  bif signed then (bif isSub then .ovfSub else .ovfAdd) else (bif isSub then .ult else .carry)

def cmpSym (K : Names) (rel : CmpRel) (signed w : Bool) (a b : Sym) : Sym :=
  let lt : BinOp := bif signed then .slt else .ult
  match rel with
  | .Eq => mkBin K .eq w a b
  | .Ne => mkNot K (mkBin K .eq w a b)
  | .Lt => mkBin K lt w a b
  | .Le => mkNot K (mkBin K lt w b a)

/-- Result shape, result term and (for checked operations) the condition to trap on. -/
def opSym (K : Names) (o : CoreOp) (args : List (Shape × Sym)) :
    Option (Shape × Sym × Option (Sym × TrapKind)) :=
  match args with
  | [(s1, a), (s2, b)] =>
    match o with
    | .Wrap bin w _ =>
      match wrapOp? bin, wb? w with
      | some op, some wb =>
        bif s1.beq (shOf wb) && s2.beq (shOf wb) then some (shOf wb, mkBin K op wb a b, none) else none
      | _, _ => none
    | .Chk bin sg w =>
      match chkSub? bin, wb? w with
      | some isSub, some wb =>
        bif s1.beq (shOf wb) && s2.beq (shOf wb) then
          some (shOf wb, mkBin K (bif isSub then .sub else .add) wb a b,
            some (.bin (ovfOp isSub (isSigned sg)) wb a b, .Overflow))
        else none
      | _, _ => none
    | .Cmp rel sg w =>
      match wb? w with
      | some wb =>
        bif s1.beq (shOf wb) && s2.beq (shOf wb) then some (.bool, cmpSym K rel (isSigned sg) wb a b, none)
        else none
      | none => none
    | .Index =>
      bif s1.beq .slice && s2.beq .w64 then
        some (.w32, .elem a b, some (mkNot K (mkBin K .ult true b (.slen a)), .Bounds))
      else none
    | _ => none
  | [(s, a)] =>
    match o with
    | .BNot => bif s.beq .bool then some (.bool, mkNot K a, none) else none
    | .Len => bif s.beq .slice then some (.w64, .slen a, none) else none
    | .Widen .U .W32 .W64 => bif s.beq .w32 then some (.w64, a, none) else none
    | _ => none
  | _ => none

/-- All result names in `t` are below `n`. -/
def closed (n : Nat) : Sym → Bool
  | .res i => Nat.blt i n
  | .bin _ _ a b => closed n a && closed n b
  | .un _ _ a => closed n a
  | .ins8 a b => closed n a && closed n b
  | .sptr a => closed n a
  | .slen a => closed n a
  | .elem a i => closed n a && closed n i
  | _ => true

/-- `t` is a name or literal of shape `sh`. The length of a slice parameter counts: the
    machine holds it in a register of its own. -/
def isValue (K : Names) (sh : Shape) : Sym → Bool
  | .lit n => Nat.blt n sh.bound
  | .var k => Shape.beq (K.vars.getD k .w64) sh
  | .res i => Shape.beq (K.ress.getD i .w64) sh && Nat.blt i K.ress.length
  | .slen (.var k) => Shape.beq sh .w64 && Shape.beq (K.vars.getD k .w64) .slice
  | _ => false

/-- The compound term `t` always has a value of shape `sh`. -/
def termShape (sh : Shape) : Sym → Bool
  | .bin op w _ _ => (Shape.beq sh .bool && op.isPred) || Shape.beq sh (shOf w)
  | .un .lnot _ _ => Shape.beq sh .bool
  | .un .eqz _ _ => Shape.beq sh .bool
  | .elem _ _ => Shape.beq sh .w32
  | _ => false

/-- Give a computed term a result name unless it already is a name or literal. A 32-bit
    value is also a 64-bit one: `widen` leaves the register as it is. -/
def bindRes (K : Names) (sh : Shape) (t : Sym) : Option (Names × Sym) :=
  bif isValue K sh t || (Shape.beq sh .w64 && isValue K .w32 t) then some (K, t)
  else bif closed K.ress.length t && termShape sh t then
    fNat K.ress.length fun n => some (⟨K.vars, K.ress ++ [sh], K.defs ++ [(t, n)]⟩, .res n)
  else none

def srcOpnd {D : Dialect} (V : View D) (np : Nat) (env : List (Shape × Sym)) :
    Opnd D → Option (Shape × Sym)
  | .Param k => bif Nat.blt k np then env[k]? else none
  | .Res k => env[np + k]?
  | .Lit v =>
    match V.lit v with
    | some (sh, n) => some (sh, .lit n)
    | none => none

def srcOpnds {D : Dialect} (V : View D) (np : Nat) (env : List (Shape × Sym)) :
    List (Opnd D) → Option (List (Shape × Sym))
  | [] => some []
  | o :: os =>
    match srcOpnd V np env o with
    | none => none
    | some v =>
      match srcOpnds V np env os with
      | none => none
      | some vs => some (v :: vs)

def srcTerm {D : Dialect} (V : View D) (np : Nat) (env : List (Shape × Sym)) : Term D → Option Tail
  | .Jump e =>
    match srcOpnds V np env e.args with
    | some a => some (.jump e.to a)
    | none => none
  | .Branch c t f =>
    match srcOpnd V np env c, srcOpnds V np env t.args, srcOpnds V np env f.args with
    | some (.bool, c'), some ta, some fa => some (.branch c' t.to ta f.to fa)
    | _, _, _ => none
  | .Return [r] =>
    match srcOpnd V np env r with
    | some (sh, v) => some (.ret sh v)
    | none => none
  | .Trap tc => some (.trap tc)
  | _ => none

/-- Computable copy of `Pcb.findSite` (which sits in a noncomputable section). -/
def siteAt : Tree Nat Pt → Pt → Option Nat
  | .leaf, _ => none
  | .node l id q r, pt =>
    match siteAt l pt with
    | some s => some s
    | none => bif Pt.beq q pt then some id else siteAt r pt

def srcInsts {D : Dialect} (V : View D) (f : FunId) (fd : Fun D) (b np : Nat) (term : Term D) :
    List (Inst D × List D.Ty) → Nat → List (Shape × Sym) → Names → Option (Names × Tail)
  | [], _, env, K =>
    match srcTerm V np env term with
    | some tl => some (K, tl)
    | none => none
  | (.Op o args, [_]) :: rest, atIdx, env, K =>
    match V.op o, srcOpnds V np env args with
    | some c, some args' =>
      match opSym K c args' with
      | none => none
      | some (sh, t, trap) =>
        fShape sh fun sh => fSym t fun t =>
        match bindRes K sh t with
        | none => none
        | some (K', v) =>
          fNames K' fun K' => fSpine (env ++ [(sh, v)]) fun env' =>
          match srcInsts V f fd b np term rest (atIdx + 1) env' K' with
          | none => none
          | some (K'', tl) =>
            match trap with
            | none => some (K'', tl)
            | some (cond, kind) =>
              bif closed K.ress.length cond then
                match siteAt fd.sites ⟨b, atIdx⟩ with
                | some site => some (K'', .check cond ⟨kind, f, site⟩ tl)
                | none => none
              else none
    | _, _ => none
  | _ :: _, _, _, _ => none

/-- Simplify the conditions with all of the block's definitions, as the machine walk does. -/
def normTail (K : Names) : Tail → Tail
  | .check c tc r => .check (simpC K c) tc (normTail K r)
  | .branch c t ta f fa => .branch (simpC K c) t ta f fa
  | t => t

/-! ## Certificates -/

structure BlockCert where
  /-- code offset of the block -/
  off : Nat
  /-- register holding each machine word of the block parameters, in order -/
  locs : List Nat
  shapes : List Shape

structure FunCert where
  blocks : List (Nat × BlockCert)
  /-- bytes of stack below the entry `rsp`; `rsp` is `sp0 - frame` in every block -/
  frame : Nat
  /-- callee-saved registers the prologue saved, with their slot offsets below `sp0` -/
  saved : List (Nat × Nat)
  /-- `rbp = sp0 - 8` in every block -/
  rbpFrame : Bool
  ret : Shape

/-- One function's bytes together with what the checker needs to walk them. -/
structure Ctx where
  code : List Nat
  len : Nat
  fc : FunCert
  /-- `ud2` offset to trap code -/
  traps : List (Nat × TrapCode)

def lookupNat {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, x => bif Nat.beq k x then some v else lookupNat rest x

def indexOf (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys =>
    bif Nat.beq y x then some 0
    else match indexOf x ys with
      | some k => some (k + 1)
      | none => none

def kindCode : TrapKind → Nat
  | .Overflow => 0 | .Bounds => 1 | .DivZero => 2 | .Narrow => 3 | .Unreachable => 4
  | .Requires => 5 | .Abort c => 6 + c.toNat

def tcBeq (a b : TrapCode) : Bool :=
  Nat.beq (kindCode a.kind) (kindCode b.kind) && Nat.beq a.fun.raw.toNat b.fun.raw.toNat
    && Nat.beq a.site b.site

def trapIs (traps : List (Nat × TrapCode)) (off : Nat) (tc : TrapCode) : Bool :=
  match lookupNat traps off with
  | some t => tcBeq t tc
  | none => false

def calleeSaved : List Nat := [3, 5, 12, 13, 14, 15]
def isCalleeSaved (r : Nat) : Bool :=
  Nat.beq r 3 || Nat.beq r 5 || Nat.ble 12 r && Nat.ble r 15
def argRegs : List Nat := [7, 6, 2, 1, 8, 9]
def allRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-! Values as machine words: a scalar is one word, a slice is its pointer and then its
    length, `unit` is none. -/

def shWords (sh : Shape) (a : Sym) : List Sym :=
  match sh with
  | .slice => [.sptr a, .slen a]
  | .unit => []
  | _ => [a]

/-- The words of block parameters `k, k+1, ...`. -/
def paramWords : Nat → List Shape → List Sym
  | _, [] => []
  | k, sh :: rest => shWords sh (.var k) ++ paramWords (k + 1) rest

def argWords : List (Shape × Sym) → List Sym
  | [] => []
  | (sh, a) :: rest => shWords sh a ++ argWords rest

/-- Symbolic value of a register that holds no parameter at the start of a block. -/
def otherReg (fc : FunCert) (r : Nat) : Sym :=
  bif Nat.beq r 4 then .sp fc.frame
  else bif fc.rbpFrame && Nat.beq r 5 then .sp 8
  else bif isCalleeSaved r && (lookupNat fc.saved r).isNone then .ent r
  else .opq r

/-- Symbolic value of register `r` at the start of a block whose parameter words `words`
    are in the registers `locs`. -/
def blockReg (fc : FunCert) (locs : List Nat) (words : List Sym) (r : Nat) : Sym :=
  match indexOf r locs with
  | some k => words.getD k (.lit 0)
  | none => otherReg fc r

def savedSlots (saved : List (Nat × Nat)) : List (Nat × Sym) :=
  saved.map (fun p => (p.2, .ent p.1))

def blockSt (fc : FunCert) (bc : BlockCert) : SymSt :=
  ⟨allRegs.map (blockReg fc bc.locs (paramWords 0 bc.shapes)), .none, savedSlots fc.saved, []⟩

def isOpq : Sym → Bool
  | .opq _ => true
  | _ => false

/-- Registers and saved slots that the target block relies on. -/
def frameOk (fc : FunCert) (locs : List Nat) (σ : SymSt) : Bool :=
  Nat.beq σ.regs.length 16 &&
  allRegs.all (fun r =>
    match indexOf r locs with
    | some _ => true
    | none => isOpq (otherReg fc r) || (σ.reg r).beq (otherReg fc r)) &&
  fc.saved.all (fun p =>
    match slotGet σ.slots p.2 with
    | some t => t.beq (.ent p.1)
    | none => false)

def shapesOk : List Shape → List (Shape × Sym) → Bool
  | [], [] => true
  | sh :: shs, (sh', _) :: as => Shape.beq sh sh' && shapesOk shs as
  | _, _ => false

/-- Register `locs[k]` holds word `words[k]`. -/
def wordsOk (σ : SymSt) : List Nat → List Sym → Bool
  | [], [] => true
  | l :: ls, w :: ws => Nat.blt l 16 && (σ.reg l).beq w && wordsOk σ ls ws
  | _, _ => false

/-- The arguments have the target's shapes and their words are in its registers. -/
def argsOk (σ : SymSt) (locs : List Nat) (shapes : List Shape) (args : List (Shape × Sym)) : Bool :=
  shapesOk shapes args && wordsOk σ locs (argWords args)

def edgeOk (C : Ctx) (t : Nat) (σ : SymSt) (to : Nat) (args : List (Shape × Sym)) : Bool :=
  match lookupNat C.fc.blocks to with
  | none => false
  | some bc => Nat.beq t bc.off && argsOk σ bc.locs bc.shapes args && frameOk C.fc bc.locs σ

/-- The code at `off` (`bytes = code.drop off`) is `mov`s followed by the `ud2` of `tc`.
    The `mov`s may not move `rsp`: a `SIGILL` handler would run on it. -/
def trapAt (C : Ctx) (tc : TrapCode) : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | fuel + 1, off, bytes =>
    fTake 15 bytes fun window =>
    match decode window with
    | some (i, len) =>
      Nat.ble (off + len) C.len &&
      (match i with
       | .ud2 => trapIs C.traps off tc
       | .movRI _ d _ =>
         !Nat.beq d 4 && fDrop len bytes fun bytes' => trapAt C tc fuel (off + len) bytes'
       | _ => false)
    | none => false

/-- `k (code.drop t)`, starting from the suffix `cbytes = code.drop coff` when it can. -/
def seek (C : Ctx) (coff : Nat) (cbytes : List Nat) (t : Nat) (k : List Nat → Bool) : Bool :=
  bif Nat.ble coff t then fDrop (t - coff) cbytes k else fDrop t C.code k

def retOk (fc : FunCert) (σ : SymSt) (sh : Shape) (v : Sym) : Bool :=
  Shape.beq sh fc.ret && (σ.reg 0).beq v && (σ.reg 4).beq (.sp 0) &&
  calleeSaved.all (fun r => (σ.reg r).beq (.ent r))

/-- Offset reached by a relative branch from `next`, if it stays inside the code. -/
def relOff (C : Ctx) (next rel : Nat) : Option Nat :=
  bif Nat.blt rel half64 then
    (bif Nat.ble (next + rel) C.len then some (next + rel) else none)
  else bif Nat.blt rel two64 && Nat.ble (two64 - rel) next then some (next - (two64 - rel))
  else none

/-- Run straight-line code from `off` (`bytes = code.drop off`) up to `start`, the offset
    of block `to`, directly or by a `jmp`, then require the edge's arguments: the
    prologue, or the moves between a `jcc` and its target block. -/
def walkTo (C : Ctx) (K : Names) (start to : Nat) (args : List (Shape × Sym)) :
    Nat → Nat → List Nat → SymSt → Bool
  | 0, _, _, _ => false
  | fuel + 1, off, bytes, σ =>
    bif Nat.beq off start then edgeOk C off σ to args else
    fTake 15 bytes fun window =>
    match decode window with
    | none => false
    | some (i, len) =>
      bif !Nat.ble (off + len) C.len then false else
      fNat (off + len) fun next => fDrop len bytes fun bytes' =>
      match i with
      | .jmp rel =>
        match relOff C next rel with
        | some t => edgeOk C t σ to args
        | none => false
      | i =>
        match symStep K C.fc.frame i σ with
        | none => false
        | some σ' => fSymSt σ' fun σ' => walkTo C K start to args fuel next bytes' σ'

/-- The edge a taken `jcc` to `t` follows: at the target block already, or through a stub. -/
def edgeVia (C : Ctx) (K : Names) (t : Nat) (σ : SymSt) (to : Nat) (args : List (Shape × Sym)) :
    Bool :=
  match lookupNat C.fc.blocks to with
  | none => false
  | some bc => fDrop t C.code fun bytes => walkTo C K bc.off to args (C.len + 1) t bytes σ

/-- Walk the bytes of a block from `off` (`bytes = code.drop off`) against `tl`.
    `cbytes = code.drop coff` is where the last trap stub was: stubs come in the order of
    their checks, so looking for the next one from there is linear overall. -/
def walk (C : Ctx) (K : Names) : Nat → Nat → List Nat → Nat → List Nat → SymSt → Tail → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, off, bytes, coff, cbytes, σ, tl =>
    fTake 15 bytes fun window =>
    match decode window with
    | none => false
    | some (i, len) =>
      bif !Nat.ble (off + len) C.len then false else
      fNat (off + len) fun next => fDrop len bytes fun bytes' =>
      match i with
      | .jmp rel =>
        match relOff C next rel with
        | none => false
        | some t =>
          match tl with
          | .jump to args => edgeOk C t σ to args
          | .trap tc => seek C coff cbytes t (trapAt C tc 4 t)
          | _ => false
      | .jcc cc rel =>
        match relOff C next rel, condRaw σ.flags cc with
        | some t, some c0 =>
          let c := simpC K c0
          match tl with
          | .check c' tc rest =>
            c'.beq c && seek C coff cbytes t fun stub =>
              trapAt C tc 4 t stub && fSym c fun c => walk C K fuel next bytes' t stub (σ.assume c) rest
          | .branch c' bt ta bf fa =>
            (c.beq c' && edgeVia C K t σ bt ta &&
              walk C K fuel next bytes' coff cbytes σ (.jump bf fa)) ||
            (c.beq (mkNot K c') && edgeVia C K t σ bf fa &&
              walk C K fuel next bytes' coff cbytes σ (.jump bt ta))
          | _ => false
        | _, _ => false
      | .ret =>
        match tl with
        | .ret sh v => retOk C.fc σ sh v
        | _ => false
      | .ud2 =>
        match tl with
        | .trap tc => trapIs C.traps off tc
        | _ => false
      | i =>
        match symStep K C.fc.frame i σ with
        | none => false
        | some σ' => fSymSt σ' fun σ' => walk C K fuel next bytes' coff cbytes σ' tl

/-! ## Function -/

/-- Parameters of the block, as names. -/
def paramEnvFrom (k : Nat) : List Shape → List (Shape × Sym)
  | [] => []
  | sh :: rest => (sh, .var k) :: paramEnvFrom (k + 1) rest

def paramEnv (shapes : List Shape) : List (Shape × Sym) := paramEnvFrom 0 shapes

def checkBlock {D : Dialect} (V : View D) (C : Ctx) (f : FunId) (fd : Fun D) (bid : Nat)
    (bc : BlockCert) (blk : Block D) : Bool :=
  Nat.beq bc.shapes.length blk.params.length && Nat.ble bc.off C.len &&
  match srcInsts V f fd bid bc.shapes.length blk.term blk.body 0 (paramEnv bc.shapes)
      ⟨bc.shapes, [], []⟩ with
  | some (K, tl) =>
    fDrop bc.off C.code fun code => fSymSt (blockSt C.fc bc) fun σ =>
    walk C K (C.len + 1) bc.off code 0 C.code σ (normTail K tl)
  | none => false

/-- Symbolic state at the function entry: the parameter words in the System V argument
    registers, `rsp = sp0`. -/
def entrySt (shapes : List Shape) : SymSt :=
  let words := paramWords 0 shapes
  ⟨allRegs.map (fun r =>
    match indexOf r (argRegs.take words.length) with
    | some k => words.getD k (.lit 0)
    | none =>
      bif Nat.beq r 4 then .sp 0 else bif isCalleeSaved r then .ent r else .opq r), .none, [], []⟩

/-- `push rbp` and a page: the most shape v1 puts below the entry `rsp`, and the most that
    can be allocated without probing for the stack's guard page. -/
def maxFrame : Nat := 4104

def certOk (fc : FunCert) : Bool :=
  Nat.ble fc.frame maxFrame &&
  fc.saved.all (fun p => slotOK fc.frame p.2 && isCalleeSaved p.1)

/-- Parameters of the declared types `tys` have the shapes `shs`. The certificate must not
    choose them for the function's own parameters: `check_sound` would be about arguments of
    other types, and `mov eax, edi; ret` would pass for `fn(x: u64) -> u64 { x }`. -/
def paramsOk {D : Dialect} (V : View D) (spec : D.Spec) : List D.Ty → List Shape → Bool
  | [], [] => true
  | t :: ts, sh :: shs =>
    (match V.param spec t with
     | some sh' => Shape.beq sh' sh
     | none => false) && paramsOk V spec ts shs
  | _, _ => false

/-! `Pcb.Tree.get` and `getNat` recurse with `Tree.rec`, which has no compiled code; these
    copies let the checker run natively. -/

def treeGet {α : Type} : Tree FunId α → FunId → Option α
  | .leaf, _ => none
  | .node l k v r, x =>
    bif FunId.beq x k then some v else bif FunId.lt x k then treeGet l x else treeGet r x

def treeGetNat {α : Type} : Tree Nat α → Nat → Option α
  | .leaf, _ => none
  | .node l k v r, x =>
    bif Nat.beq x k then some v else bif natBlt x k then treeGetNat l x else treeGetNat r x

def checkFun {D : Dialect} (V : View D) (p : Prog D) (f : FunId) (C : Ctx) : Bool :=
  match treeGet p.funs f with
  | none => false
  | some fd =>
    Nat.beq C.len C.code.length && certOk C.fc &&
    (match lookupNat C.fc.blocks fd.entry, treeGetNat fd.blocks fd.entry with
     | some bc, some blk =>
       paramsOk V fd.spec blk.params bc.shapes &&
       Nat.beq bc.shapes.length fd.arity && Nat.ble (paramWords 0 bc.shapes).length 6 &&
       walkTo C ⟨bc.shapes, [], []⟩ bc.off fd.entry (paramEnv bc.shapes) (C.len + 1) 0 C.code
         (entrySt bc.shapes)
     | _, _ => false) &&
    C.fc.blocks.all (fun q =>
      match treeGetNat fd.blocks q.1 with
      | some blk => checkBlock V C f fd q.1 q.2 blk
      | none => false)

/-! ## The Core0 view -/

def coreLit : Pcb.Val → Option (Shape × Nat)
  | .Unit => some (.unit, 0)
  | .Bool b => some (.bool, b2n b)
  | .Word .W32 n => bif Nat.blt n two32 then some (.w32, n) else none
  | .Word .W64 n => bif Nat.blt n two64 then some (.w64, n) else none
  | _ => none

/-- Computable copy of `Pcb.Radix.get` (same reason as `treeGet`). -/
def radixGet {α : Type} : Radix α → Nat → Option α
  | .empty, _ => none
  | .leaf v, i => bif Nat.beq i 0 then some v else none
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, i =>
    let q := i / 16
    match i % 16 with
    | 0 => radixGet c0 q | 1 => radixGet c1 q | 2 => radixGet c2 q | 3 => radixGet c3 q
    | 4 => radixGet c4 q | 5 => radixGet c5 q | 6 => radixGet c6 q | 7 => radixGet c7 q
    | 8 => radixGet c8 q | 9 => radixGet c9 q | 10 => radixGet c10 q | 11 => radixGet c11 q
    | 12 => radixGet c12 q | 13 => radixGet c13 q | 14 => radixGet c14 q | _ => radixGet c15 q

/-- The types the checker passes: `()`, `bool`, the 32 and 64-bit words and slices of 32-bit
    words (the only regions). Others (`u8`, `u16`, aggregates, pointers, tokens) reject. -/
def coreParam (spec : FunSpec) (t : TyIx) : Option Shape :=
  match radixGet spec.types t with
  | some .Unit => some .unit
  | some .Bool => some .bool
  | some (.Word .W32) => some .w32
  | some (.Word .W64) => some .w64
  | some (.Slice e) =>
    match radixGet spec.types e with
    | some (.Word .W32) => some .slice
    | _ => none
  | _ => none

def coreView (Wo : Pcb.Oracle) (X : Exts) : View (CoreD Wo X) where
  op := fun t => some t.op
  lit := coreLit
  param := coreParam

end X64.Chk
