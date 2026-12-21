/- The correctness statement for the compiler of `compiler/proved/cc_expr.tl`: the bytes it
   produces, run in the x86_64 model, compute the value of the expression.

   This file and the model (`Machine`, `Decode`, `Instr`, `Basic`) are what a reader has to
   trust; everything in `CcProof.lean` and every contract of the compiler is checked. -/
import machine.lean.X64.Machine

namespace X64.Cc

/-! ## The source language -/

/-- The comparisons of `u64` values. -/
inductive Cmp where
  | lt | le | gt | ge | eq | ne

def Cmp.holds : Cmp → Nat → Nat → Bool
  | .lt, x, y => Nat.blt x y
  | .le, x, y => Nat.ble x y
  | .gt, x, y => Nat.blt y x
  | .ge, x, y => Nat.ble y x
  | .eq, x, y => Nat.beq x y
  | .ne, x, y => !Nat.beq x y

/-- The operand that names a comparison in the compiler's input. -/
def Cmp.index : Cmp → Nat
  | .lt => 0 | .le => 1 | .gt => 2 | .ge => 3 | .eq => 4 | .ne => 5

/-- Expressions over `u64` parameters and constants, and the elements of a `&[u32]` slice. -/
inductive Expr where
  | const (k : Nat)
  | param (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | cmp (op : Cmp) (a b : Expr)
  | ite (c a b : Expr)
  | var (i : Nat)
  | letE (e body : Expr)
  | fold (count init body : Expr)
  | get (i : Expr)
  | wadd (a b : Expr)

/-- `k` more rounds of a `fold`, from index `i` with accumulator `acc`: `f i acc` is the next
    accumulator, and a round that traps traps. -/
def iter (f : Nat → Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | k + 1, i, acc =>
    match f i acc with
    | some v => iter f k (i + 1) v
    | none => none

/-- The value of an expression, `none` if it traps: `+` traps on overflow and `-` on underflow. A
    comparison is 1 if it holds and 0 if not. The left operand is evaluated first. `if c {a} else {b}`
    evaluates `c`, then `a` if it is not 0 and `b` if it is; the other branch is not evaluated, so it
    cannot trap. `let x = e; body` always evaluates `e` first, so it traps if `e` does even when
    `body` never uses `x`; then it evaluates `body` with the value bound. `env` holds the bound
    values, innermost first, and `var i` is the `i`-th of them. `fold(n, init, body)` evaluates `n`
    and then `init`, and runs `body` `n` times, for `i` from 0 to `n - 1`, with the accumulator bound
    as variable 0 and `i` as variable 1; the first accumulator is `init`, each value of `body` is the
    next, and the result is the last. A trap in any round traps. `get i` evaluates `i` and is element
    `i` of the slice `xs`, widened to `u64`; it traps past the end. `wadd` is `u64::wrapping_add`:
    the low 64 bits of the sum, without a trap. -/
def Expr.eval (args : List Nat) (xs : List UInt32) (env : List Nat) : Expr → Option Nat
  | .const k => some k
  | .param i => args[i]?
  | .add a b =>
    match a.eval args xs env, b.eval args xs env with
    | some x, some y => bif Nat.blt (x + y) two64 then some (x + y) else none
    | _, _ => none
  | .sub a b =>
    match a.eval args xs env, b.eval args xs env with
    | some x, some y => bif Nat.ble y x then some (x - y) else none
    | _, _ => none
  | .cmp op a b =>
    match a.eval args xs env, b.eval args xs env with
    | some x, some y => some (bif op.holds x y then 1 else 0)
    | _, _ => none
  | .ite c a b =>
    match c.eval args xs env with
    | some x => bif Nat.beq x 0 then b.eval args xs env else a.eval args xs env
    | none => none
  | .var i => env[i]?
  | .letE e body =>
    match e.eval args xs env with
    | some x => body.eval args xs (x :: env)
    | none => none
  | .fold count init body =>
    match count.eval args xs env, init.eval args xs env with
    | some k, some a => iter (fun i acc => body.eval args xs (acc :: i :: env)) k 0 a
    | _, _ => none
  | .get i =>
    match i.eval args xs env with
    | some k => xs[k]?.map (·.toNat)
    | none => none
  | .wadd a b =>
    match a.eval args xs env, b.eval args xs env with
    | some x, some y => some ((x + y) % two64)
    | _, _ => none

/-- Constants are `u64` values and parameters name one of the `n` arguments passed in
    registers. -/
def Expr.wf (n : Nat) : Expr → Prop
  | .const k => k < two64
  | .param i => i < n ∧ i < 6
  | .add a b => a.wf n ∧ b.wf n
  | .sub a b => a.wf n ∧ b.wf n
  | .cmp _ a b => a.wf n ∧ b.wf n
  | .ite c a b => c.wf n ∧ a.wf n ∧ b.wf n
  | .var _ => True
  | .letE e body => e.wf n ∧ body.wf n
  | .fold count init body => count.wf n ∧ init.wf n ∧ body.wf n
  | .get i => i.wf n
  | .wadd a b => a.wf n ∧ b.wf n

/-- Whether `e` reads the slice. -/
def Expr.reads : Expr → Bool
  | .const _ => false
  | .param _ => false
  | .add a b => a.reads || b.reads
  | .sub a b => a.reads || b.reads
  | .cmp _ a b => a.reads || b.reads
  | .ite c a b => c.reads || a.reads || b.reads
  | .var _ => false
  | .letE e body => e.reads || body.reads
  | .fold count init body => count.reads || init.reads || body.reads
  | .get _ => true
  | .wadd a b => a.reads || b.reads

/-- The offset from the top of the stack of the `i`-th bound value, innermost 0. A stack shape says,
    top first, whether each value on the stack is bound by a `let` (`true`) or is a pending operand
    (`false`). -/
def slotOf : List Bool → Nat → Option Nat
  | [], _ => none
  | false :: s, i => (slotOf s i).map (· + 1)
  | true :: _, 0 => some 0
  | true :: s, i + 1 => (slotOf s i).map (· + 1)

/-- The compiler's input: `e` in postfix order as parallel slices, tags `0` constant, `1`
    parameter, `2` add, `3` sub, `4` a comparison, `5` `if`, `6` `else`, `7` `end`, `8` the end of
    a `let`, `9` a bound value, `10` to `13` the markers of a `fold`, `14` an element of the slice,
    `15` the wrapping add. The operand of `add`, `sub`, `8`, `14`, `15` and the markers is ignored;
    that of a comparison says which it is, and that of `9` is the offset of the value in the stack.
    `if c {a} else {b}` is `c 5 a 6 b 7`, `let x = e; body` is `e body 8`, `get i` is `i 14` and
    `fold(n, init, body)` is `n init 10 11 12 body 13`, where in `body` the stack holds a return
    address over the accumulator, the index and the count. The first argument is the shape of the
    stack where the code of `e` runs. -/
inductive Encodes : List Bool → Expr → List Nat → List Nat → Prop where
  | const {s : List Bool} (k : Nat) : Encodes s (.const k) [0] [k]
  | param {s : List Bool} (i : Nat) : Encodes s (.param i) [1] [i]
  | add {s : List Bool} {a b : Expr} {ta va tb vb : List Nat} (x : Nat) :
      Encodes s a ta va → Encodes (false :: s) b tb vb →
        Encodes s (.add a b) (ta ++ tb ++ [2]) (va ++ vb ++ [x])
  | sub {s : List Bool} {a b : Expr} {ta va tb vb : List Nat} (x : Nat) :
      Encodes s a ta va → Encodes (false :: s) b tb vb →
        Encodes s (.sub a b) (ta ++ tb ++ [3]) (va ++ vb ++ [x])
  | cmp {s : List Bool} {a b : Expr} {ta va tb vb : List Nat} (op : Cmp) :
      Encodes s a ta va → Encodes (false :: s) b tb vb →
        Encodes s (.cmp op a b) (ta ++ tb ++ [4]) (va ++ vb ++ [op.index])
  | ite {s : List Bool} {c a b : Expr} {tc vc ta va tb vb : List Nat} (x y z : Nat) :
      Encodes s c tc vc → Encodes s a ta va → Encodes s b tb vb →
        Encodes s (.ite c a b) (tc ++ [5] ++ ta ++ [6] ++ tb ++ [7]) (vc ++ [x] ++ va ++ [y] ++ vb ++ [z])
  | letE {s : List Bool} {e body : Expr} {te ve tb vb : List Nat} (x : Nat) :
      Encodes s e te ve → Encodes (true :: s) body tb vb →
        Encodes s (.letE e body) (te ++ tb ++ [8]) (ve ++ vb ++ [x])
  | var {s : List Bool} {i k : Nat} : slotOf s i = some k → Encodes s (.var i) [9] [k]
  | fold {s : List Bool} {count init body : Expr} {tn vn ti vi tb vb : List Nat} (w x y z : Nat) :
      Encodes s count tn vn → Encodes (false :: s) init ti vi →
        Encodes (false :: true :: true :: false :: s) body tb vb →
          Encodes s (.fold count init body) (tn ++ ti ++ [10, 11, 12] ++ tb ++ [13])
            (vn ++ vi ++ [w, x, y] ++ vb ++ [z])
  | get {s : List Bool} {i : Expr} {t v : List Nat} (x : Nat) :
      Encodes s i t v → Encodes s (.get i) (t ++ [14]) (v ++ [x])
  | wadd {s : List Bool} {a b : Expr} {ta va tb vb : List Nat} (x : Nat) :
      Encodes s a ta va → Encodes (false :: s) b tb vb →
        Encodes s (.wadd a b) (ta ++ tb ++ [15]) (va ++ vb ++ [x])

/-! ## Running the code -/

/-- System V integer argument registers: rdi rsi rdx rcx r8 r9. -/
def argReg : Nat → Nat
  | 0 => 7 | 1 => 6 | 2 => 2 | 3 => 1 | 4 => 8 | _ => 9

/-- Callee-saved registers: rbx rbp r12..r15. -/
def savedRegs : List Nat := [3, 5, 12, 13, 14, 15]

/-- A call of the code: it is loaded executable at `addr`, the arguments are in the argument
    registers, `rsp` points at the return address, and `depth` bytes of stack below it are
    writable. -/
structure AtEntry (code args : List Nat) (addr depth : Nat) (s : State) : Prop where
  running : s.status = .running
  rip : s.rip = addr
  regs : s.regs.length = 16
  codeByte : ∀ i (h : i < code.length), s.mem.perm (addr + i) = .rx ∧ s.mem.val (addr + i) = code[i]
  codeEnd : addr + code.length < two64
  arg : ∀ i (h : i < args.length), s.reg (argReg i) = args[i]
  room : depth ≤ s.reg 4
  top : s.reg 4 + 8 < two64
  stack : ∀ a, s.reg 4 - depth ≤ a → a < s.reg 4 + 8 → s.mem.perm a = .rw
  slot : s.retSlot = s.reg 4

/-- The slice `xs`, a `&[u32]` passed first: its address in `rdi` (`args[0]`), its length in
    `args[1]`, and its elements in readable memory outside the stack, as in `X64.M1.AtEntry`. -/
structure SliceArg (args : List Nat) (xs : List UInt32) (depth : Nat) (s : State) : Prop where
  len : args[1]? = some xs.length
  fits : s.reg 7 + 4 * xs.length ≤ two64
  data : ∀ (i : Nat) (x : UInt32), xs[i]? = some x → loadLE s.mem (s.reg 7 + 4 * i) 4 = x.toNat
  access : ∀ a, s.reg 7 ≤ a → a < s.reg 7 + 4 * xs.length →
    (s.mem.perm a = .r ∨ s.mem.perm a = .rw) ∧ (a < s.reg 4 - depth ∨ s.reg 4 + 8 ≤ a)

/-- The call returned `v`: to the caller's address, with the stack popped, the callee-saved
    registers, the output and all memory outside the `depth` bytes below `rsp` unchanged. -/
structure Returns (s t : State) (depth v : Nat) : Prop where
  status : t.status = .returned
  rip : t.rip = loadLE s.mem (s.reg 4) 8
  rax : t.reg 0 = v
  rsp : t.reg 4 = s.reg 4 + 8
  saved : ∀ r ∈ savedRegs, t.reg r = s.reg r
  trace : t.trace = s.trace
  mem : ∀ a, a < s.reg 4 - depth ∨ s.reg 4 ≤ a → t.mem.val a = s.mem.val a

/-- The call stopped on a `ud2` of the code. -/
structure Traps (code : List Nat) (addr : Nat) (s t : State) : Prop where
  status : t.status = .trapped
  rip : addr ≤ t.rip ∧ t.rip < addr + code.length
  trace : t.trace = s.trace

/-- Every call of `code` with `args` in a state satisfying `also` ends as `result` says. -/
def Computes (code args : List Nat) (depth : Nat) (also : State → Prop) : Option Nat → Prop
  | some v => ∀ o addr s, AtEntry code args addr depth s → also s → ∃ k, Returns s (run o k s) depth v
  | none => ∀ o addr s, AtEntry code args addr depth s → also s → ∃ k, Traps code addr s (run o k s)

/-- `code` is a correct compilation of the postfix program `(tags, vals)`: it is a byte string,
    and it computes every expression the program encodes. One that reads the slice is computed in
    the calls that pass it; for one that does not, `SliceArg` is not assumed and `xs` is unused. -/
def Correct (code tags vals : List Nat) : Prop :=
  (∀ b ∈ code, b < 256) ∧
  ∀ (e : Expr) (args : List Nat) (xs : List UInt32), Encodes [] e tags vals → e.wf args.length →
    args.length ≤ 6 → (∀ a ∈ args, a < two64) →
    Computes code args (8 * tags.length)
      (fun s => e.reads = true → SliceArg args xs (8 * tags.length) s) (e.eval args xs [])

end X64.Cc
