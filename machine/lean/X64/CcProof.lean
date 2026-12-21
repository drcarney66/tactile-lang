/- Proof of `CcStatement.Correct` for the code of `compiler/proved/cc_expr.tl`.

   The first section states what that compiler's contracts name. Its lemmas are applied to the
   compiler's functional model, so `len`, `getD` and `push` are the model's list operations
   (the kernels identify the two by unfolding both). Nothing here is trusted. -/
import machine.lean.X64.CcStatement
import machine.lean.X64.CcSumStatement
import machine.lean.X64.DecodePrefix

namespace X64.Cc
open X64.Exec

/-! ## What the compiler's contracts name -/

noncomputable def len (t : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ m => m.succ) t

noncomputable def getD (t : List Nat) (n d : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ h => h)
    (fun x _ ih y z => Nat.rec (motive := fun _ => Nat) x (fun x7 _ => ih x7 z) y) t n d

def push (c : List Nat) (b : Nat) : List Nat := c ++ [b]

/-- `mov rax, v; push rax` -/
def constCode (v : Nat) : List Nat :=
  [0x48, 0xB8, v % 256, v / 256 % 256, v / 65536 % 256, v / 16777216 % 256,
   v / 4294967296 % 256, v / 1099511627776 % 256, v / 281474976710656 % 256,
   v / 72057594037927936 % 256, 0x50]

/-- `push` of the argument register -/
def paramCode : Nat → List Nat
  | 0 => [0x57]
  | 1 => [0x56]
  | 2 => [0x52]
  | 3 => [0x51]
  | 4 => [0x41, 0x50]
  | _ => [0x41, 0x51]

/-- `pop r10; pop rax; cmp rax, r10; setcc al; movzx eax, al; push rax`, where `set` is the
    second opcode byte of the `setcc`. -/
def setCode (set : Nat) : List Nat :=
  [0x41, 0x5A, 0x58, 0x4C, 0x39, 0xD0, 0x0F, set, 0xC0, 0x0F, 0xB6, 0xC0, 0x50]

/-- `setb`, `setbe`, `seta`, `setae`, `sete`, `setne`, by `Cmp.index`. -/
def setOp : Nat → Nat
  | 0 => 0x92
  | 1 => 0x96
  | 2 => 0x97
  | 3 => 0x93
  | 4 => 0x94
  | _ => 0x95

/-- `pop r10; pop rax; sub rax, r10; jnc +2; ud2; push rax` -/
def subCode : List Nat := [0x41, 0x5A, 0x58, 0x4C, 0x29, 0xD0, 0x73, 0x02, 0x0F, 0x0B, 0x50]

/-- `pop r10; pop rax; add rax, r10; jnc +2; ud2; push rax` -/
def addCode : List Nat := [0x41, 0x5A, 0x58, 0x4C, 0x01, 0xD0, 0x73, 0x02, 0x0F, 0x0B, 0x50]

/-- `pop r10; pop rax; add rax, r10; push rax` -/
def waddCode : List Nat := [0x41, 0x5A, 0x58, 0x4C, 0x01, 0xD0, 0x50]

/-- `test r11, r11; jnz +n`, before an operator's `n` bytes: r11 counts the `if`s being skipped,
    and skipped code does nothing. -/
def guardCode (n : Nat) : List Nat := [0x4D, 0x85, 0xDB, 0x75, n]

def guarded (c : List Nat) : List Nat := guardCode c.length ++ c

/-- `if`: `test r11, r11; jz pop; add r11, 1; jmp end; pop: pop rax; test rax, rax; jnz end;
    mov r11d, 1; end:` -/
def ifCode : List Nat :=
  [0x4D, 0x85, 0xDB, 0x74, 0x09, 0x49, 0x83, 0xC3, 0x01, 0xE9, 0x0C, 0x00, 0x00, 0x00,
   0x58, 0x48, 0x85, 0xC0, 0x75, 0x06, 0x41, 0xBB, 0x01, 0x00, 0x00, 0x00]

/-- `else`: `cmp r11, 1; ja end; jz zero; mov r11d, 1; jmp end; zero: xor r11d, r11d; end:` -/
def elseCode : List Nat :=
  [0x49, 0x83, 0xFB, 0x01, 0x77, 0x10, 0x74, 0x0B, 0x41, 0xBB, 0x01, 0x00, 0x00, 0x00,
   0xE9, 0x03, 0x00, 0x00, 0x00, 0x45, 0x31, 0xDB]

/-- `end`: `test r11, r11; jz end; sub r11, 1; end:` -/
def fiCode : List Nat := [0x4D, 0x85, 0xDB, 0x74, 0x04, 0x49, 0x83, 0xEB, 0x01]

/-- `pop rax; pop r10; push rax`: the body's value in place of the bound one under it. -/
def secondCode : List Nat := [0x58, 0x41, 0x5A, 0x50]

/-- `movabs rax, k; add rax, rax` thrice; `add rax, rsp; mov rax, [rax]; push rax`: a copy of the
    value `k` down the stack. -/
def varCode (k : Nat) : List Nat :=
  [0x48, 0xB8, k % 256, k / 256 % 256, k / 65536 % 256, k / 16777216 % 256,
    k / 4294967296 % 256, k / 1099511627776 % 256, k / 281474976710656 % 256,
    k / 72057594037927936 % 256] ++
  [0x48, 0x01, 0xC0, 0x48, 0x01, 0xC0, 0x48, 0x01, 0xC0, 0x48, 0x01, 0xE0, 0x48, 0x8B, 0x00, 0x50]

/-- A fold's setup: `pop r10; xor eax, eax; push rax; push r10`, the index under the
    accumulator. -/
def setupCode : List Nat := [0x41, 0x5A, 0x31, 0xC0, 0x50, 0x41, 0x52]

/-- The head of a `fold`. Skipped, it counts as `if` does and jumps to the body. Else at `top`:
    `mov rax, [rsp+8]; mov r10, [rsp+16]; cmp rax, r10; jb go`; when the index has reached the
    count, `mov r11d, 1` and a jump to the body; at `go`, `call body`. -/
def enterCode : List Nat :=
  [0x4D, 0x85, 0xDB, 0x74, 0x09, 0x49, 0x83, 0xC3, 0x01, 0xE9, 0x2F, 0x00, 0x00, 0x00] ++
  [0x48, 0x8B, 0x44, 0x24, 0x08, 0x4C, 0x8B, 0x54, 0x24, 0x10, 0x4C, 0x39, 0xD0, 0x72, 0x0B] ++
  [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x15, 0x00, 0x00, 0x00] ++
  [0xE8, 0x10, 0x00, 0x00, 0x00]

/-- After the body returns with its value in rax: `pop r10; pop r10; add r10, 1; push r10;
    push rax; jmp top`: the value replaces the accumulator and the index goes up. -/
def nextCode : List Nat := [0x41, 0x5A, 0x41, 0x5A, 0x49, 0x83, 0xC2, 0x01, 0x41, 0x52, 0x50, 0xE9, 0xD1, 0xFF, 0xFF, 0xFF]

/-- The end of a body. Running: `pop rax; ret`. When the loop is done (r11 = 1): drop the index and
    the count from under the accumulator. Skipped either way: `sub r11, 1`. -/
def closeCode : List Nat :=
  [0x49, 0x83, 0xFB, 0x01, 0x77, 0x0A, 0x74, 0x02, 0x58, 0xC3] ++
  [0x58, 0x41, 0x5A, 0x41, 0x5A, 0x50, 0x49, 0x83, 0xEB, 0x01]

/-- `xor r11d, r11d`: nothing is skipped at the start. -/
def prologue : List Nat := [0x45, 0x31, 0xDB]

/-- `pop rax; cmp rax, rsi; jb +2; ud2`: the index is below the length, or a trap. -/
def checkCode : List Nat := [0x58, 0x48, 0x39, 0xF0, 0x72, 0x02, 0x0F, 0x0B]

/-- `add rax, rax; add rax, rax; add rax, rdi; mov eax, [rax]; push rax`: element `rax`. -/
def loadCode : List Nat := [0x48, 0x01, 0xC0, 0x48, 0x01, 0xC0, 0x48, 0x01, 0xF8, 0x8B, 0x00, 0x50]

def getCode : List Nat := checkCode ++ loadCode

def opCode (t v : Nat) : List Nat :=
  match t with
  | 0 => guarded (constCode v)
  | 1 => guarded (paramCode v)
  | 3 => guarded subCode
  | 4 => guarded (setCode (setOp v))
  | 5 => ifCode
  | 6 => elseCode
  | 7 => fiCode
  | 8 => guarded secondCode
  | 9 => guarded (varCode v)
  | 10 => guarded setupCode
  | 11 => enterCode
  | 12 => nextCode
  | 13 => closeCode
  | 14 => guarded getCode
  | 15 => guarded waddCode
  | _ => guarded addCode

/-- The prologue and the code of the first `n` entries of the program. -/
noncomputable def codeOf (tags vals : List Nat) : Nat → List Nat
  | 0 => prologue
  | n + 1 => codeOf tags vals n ++ opCode (getD tags n 0) (getD vals n 0)

def Body (tags vals : List Nat) (n : Nat) (code : List Nat) : Prop := code = codeOf tags vals n

/-- `c'` is `c` followed by the code of the entry `(t, v)`. -/
def OpStep (t v : Nat) (c c' : List Nat) : Prop := c' = c ++ opCode t v

theorem Body.nil (tags vals : List Nat) : Body tags vals 0 (push (push (push [] 0x45) 0x31) 0xDB) := rfl

theorem Body.step (tags vals : List Nat) (n : Nat) (c c' : List Nat) (h : Body tags vals n c)
    (_hn : n < len tags) (hs : OpStep (getD tags n 0) (getD vals n 0) c c') :
    Body tags vals (n + 1) c' := by
  unfold Body OpStep at *
  rw [hs, h]
  rfl

set_option linter.unusedSimpArgs false

theorem OpStep.const (t v : Nat) (c c' : List Nat) (ht : t = 0)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0B) 0x48) 0xB8) (v % 256)) (v / 256 % 256)) (v / 65536 % 256)) (v / 16777216 % 256)) (v / 4294967296 % 256)) (v / 1099511627776 % 256)) (v / 281474976710656 % 256)) (v / 72057594037927936 % 256)) 0x50) : OpStep t v c c' := by
  subst ht h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.param0 (t v : Nat) (c c' : List Nat) (ht : t = 1) (hv : v = 0)
    (h : c' = push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x01) 0x57) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.param1 (t v : Nat) (c c' : List Nat) (ht : t = 1) (hv : v = 1)
    (h : c' = push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x01) 0x56) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.param2 (t v : Nat) (c c' : List Nat) (ht : t = 1) (hv : v = 2)
    (h : c' = push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x01) 0x52) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.param3 (t v : Nat) (c c' : List Nat) (ht : t = 1) (hv : v = 3)
    (h : c' = push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x01) 0x51) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.param4 (t v : Nat) (c c' : List Nat) (ht : t = 1) (hv : v = 4)
    (h : c' = push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x02) 0x41) 0x50) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.param5 (t v : Nat) (c c' : List Nat) (ht : t = 1) (h0 : v ≠ 0) (h1 : v ≠ 1)
    (h2 : v ≠ 2) (h3 : v ≠ 3) (h4 : v ≠ 4)
    (h : c' = push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x02) 0x41) 0x51) : OpStep t v c c' := by
  subst ht h
  obtain ⟨n, rfl⟩ : ∃ n, v = n + 5 := ⟨v - 5, by omega⟩
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.add (t v : Nat) (c c' : List Nat) (h0 : t ≠ 0) (h1 : t ≠ 1) (h3 : t ≠ 3)
    (h4 : t ≠ 4) (h5 : t ≠ 5) (h6 : t ≠ 6) (h7 : t ≠ 7) (h8 : t ≠ 8) (h9 : t ≠ 9)
    (h10 : t ≠ 10) (h11 : t ≠ 11) (h12 : t ≠ 12) (h13 : t ≠ 13) (h14 : t ≠ 14)
    (h15 : t ≠ 15)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0B) 0x41) 0x5A) 0x58) 0x4C) 0x01) 0xD0) 0x73) 0x02) 0x0F) 0x0B) 0x50) : OpStep t v c c' := by
  subst h
  have : t = 2 ∨ ∃ n, t = n + 16 := by
    rcases Nat.lt_or_ge t 16 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨t - 16, by omega⟩
  rcases this with rfl | ⟨n, rfl⟩ <;>
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.sub (t v : Nat) (c c' : List Nat) (ht : t = 3)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0B) 0x41) 0x5A) 0x58) 0x4C) 0x29) 0xD0) 0x73) 0x02) 0x0F) 0x0B) 0x50) : OpStep t v c c' := by
  subst ht h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.lt (t v : Nat) (c c' : List Nat) (ht : t = 4) (hv : v = 0)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0D) 0x41) 0x5A) 0x58) 0x4C) 0x39) 0xD0) 0x0F) 0x92) 0xC0) 0x0F) 0xB6) 0xC0) 0x50) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.le (t v : Nat) (c c' : List Nat) (ht : t = 4) (hv : v = 1)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0D) 0x41) 0x5A) 0x58) 0x4C) 0x39) 0xD0) 0x0F) 0x96) 0xC0) 0x0F) 0xB6) 0xC0) 0x50) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.gt (t v : Nat) (c c' : List Nat) (ht : t = 4) (hv : v = 2)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0D) 0x41) 0x5A) 0x58) 0x4C) 0x39) 0xD0) 0x0F) 0x97) 0xC0) 0x0F) 0xB6) 0xC0) 0x50) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.ge (t v : Nat) (c c' : List Nat) (ht : t = 4) (hv : v = 3)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0D) 0x41) 0x5A) 0x58) 0x4C) 0x39) 0xD0) 0x0F) 0x93) 0xC0) 0x0F) 0xB6) 0xC0) 0x50) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.eq (t v : Nat) (c c' : List Nat) (ht : t = 4) (hv : v = 4)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0D) 0x41) 0x5A) 0x58) 0x4C) 0x39) 0xD0) 0x0F) 0x94) 0xC0) 0x0F) 0xB6) 0xC0) 0x50) : OpStep t v c c' := by
  subst ht hv h
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.ne (t v : Nat) (c c' : List Nat) (ht : t = 4) (h0 : v ≠ 0) (h1 : v ≠ 1)
    (h2 : v ≠ 2) (h3 : v ≠ 3) (h4 : v ≠ 4)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x0D) 0x41) 0x5A) 0x58) 0x4C) 0x39) 0xD0) 0x0F) 0x95) 0xC0) 0x0F) 0xB6) 0xC0) 0x50) : OpStep t v c c' := by
  subst ht h
  obtain ⟨n, rfl⟩ : ∃ n, v = n + 5 := ⟨v - 5, by omega⟩
  simp [OpStep, opCode, guarded, guardCode, constCode, paramCode, subCode, addCode, setCode, setOp, ifCode, elseCode, fiCode, push]

theorem OpStep.ite (t v : Nat) (c m c' : List Nat) (ht : t = 5)
    (hm : m = push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x74) 0x09) 0x49) 0x83) 0xC3) 0x01) 0xE9) 0x0C) 0x00) 0x00)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (m) 0x00) 0x58) 0x48) 0x85) 0xC0) 0x75) 0x06) 0x41) 0xBB) 0x01) 0x00) 0x00) 0x00) : OpStep t v c c' := by
  subst ht
  simp only [OpStep, opCode, ifCode, h, hm, push, List.append_assoc, List.cons_append, List.nil_append]

theorem OpStep.else_ (t v : Nat) (c m c' : List Nat) (ht : t = 6)
    (hm : m = push (push (push (push (push (push (push (push (push (push (push (c) 0x49) 0x83) 0xFB) 0x01) 0x77) 0x10) 0x74) 0x0B) 0x41) 0xBB) 0x01)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (m) 0x00) 0x00) 0x00) 0xE9) 0x03) 0x00) 0x00) 0x00) 0x45) 0x31) 0xDB) : OpStep t v c c' := by
  subst ht
  simp only [OpStep, opCode, elseCode, h, hm, push, List.append_assoc, List.cons_append, List.nil_append]

theorem OpStep.fi (t v : Nat) (c c' : List Nat) (ht : t = 7)
    (h : c' = push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x74) 0x04) 0x49) 0x83) 0xEB) 0x01) : OpStep t v c c' := by
  subst ht
  simp only [OpStep, opCode, fiCode, h, push, List.append_assoc, List.cons_append, List.nil_append]


/-! ## Lists and programs -/

theorem OpStep.second (t v : Nat) (c c' : List Nat) (ht : t = 8)
    (h : c' = push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x04) 0x58) 0x41) 0x5A) 0x50) : OpStep t v c c' := by
  subst ht h
  simp [OpStep, opCode, guarded, guardCode, secondCode, push]

theorem OpStep.var (t v : Nat) (c m c' : List Nat) (ht : t = 9)
    (hm : m = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x1A) 0x48) 0xB8) (v % 256)) (v / 256 % 256)) (v / 65536 % 256)) (v / 16777216 % 256)) (v / 4294967296 % 256)) (v / 1099511627776 % 256)) (v / 281474976710656 % 256)) (v / 72057594037927936 % 256))
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (m) 0x48) 0x01) 0xC0) 0x48) 0x01) 0xC0) 0x48) 0x01) 0xC0) 0x48) 0x01) 0xE0) 0x48) 0x8B) 0x00) 0x50) : OpStep t v c c' := by
  subst ht
  simp only [OpStep, opCode, guarded, guardCode, varCode, push, List.length_append, List.length_cons,
    List.length_nil, List.append_assoc, List.cons_append, List.nil_append] at hm h ⊢
  rw [h, hm]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem OpStep.setup (t v : Nat) (c c' : List Nat) (ht : t = 10)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x07) 0x41) 0x5A) 0x31) 0xC0) 0x50) 0x41) 0x52) : OpStep t v c c' := by
  subst ht h
  simp [OpStep, opCode, guarded, guardCode, setupCode, push]

/-- The head of a `fold` after its first 15 bytes. -/
def enterTail : List Nat :=
  [0x8B, 0x44, 0x24, 0x08, 0x4C, 0x8B, 0x54, 0x24, 0x10, 0x4C, 0x39, 0xD0, 0x72, 0x0B, 0x41, 0xBB, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x15, 0x00, 0x00, 0x00, 0xE8, 0x10, 0x00, 0x00, 0x00]

def EnterTail (c c' : List Nat) : Prop := c' = c ++ enterTail

theorem EnterTail.of (c m c' : List Nat)
    (hm : m = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x8B) 0x44) 0x24) 0x08) 0x4C) 0x8B) 0x54) 0x24) 0x10) 0x4C) 0x39) 0xD0) 0x72) 0x0B) 0x41)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (m) 0xBB) 0x01) 0x00) 0x00) 0x00) 0xE9) 0x15) 0x00) 0x00) 0x00) 0xE8) 0x10) 0x00) 0x00) 0x00) : EnterTail c c' := by
  simp only [EnterTail, enterTail, push, List.append_assoc, List.cons_append, List.nil_append] at hm h ⊢
  rw [h, hm]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem OpStep.enter (t v : Nat) (c m c' : List Nat) (ht : t = 11)
    (hm : m = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x74) 0x09) 0x49) 0x83) 0xC3) 0x01) 0xE9) 0x2F) 0x00) 0x00) 0x00) 0x48)
    (h : EnterTail m c') : OpStep t v c c' := by
  subst ht
  unfold EnterTail at h
  simp only [push, List.append_assoc, List.cons_append, List.nil_append] at hm
  subst h hm
  show _ ++ enterTail = c ++ enterCode
  rw [List.append_assoc]
  rfl

theorem OpStep.next (t v : Nat) (c c' : List Nat) (ht : t = 12)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x41) 0x5A) 0x41) 0x5A) 0x49) 0x83) 0xC2) 0x01) 0x41) 0x52) 0x50) 0xE9) 0xD1) 0xFF) 0xFF) 0xFF) : OpStep t v c c' := by
  subst ht h
  simp [OpStep, opCode, nextCode, push]

theorem OpStep.close (t v : Nat) (c m c' : List Nat) (ht : t = 13)
    (hm : m = push (push (push (push (push (push (push (push (push (push (c) 0x49) 0x83) 0xFB) 0x01) 0x77) 0x0A) 0x74) 0x02) 0x58) 0xC3)
    (h : c' = push (push (push (push (push (push (push (push (push (push (m) 0x58) 0x41) 0x5A) 0x41) 0x5A) 0x50) 0x49) 0x83) 0xEB) 0x01) : OpStep t v c c' := by
  subst ht h hm
  simp only [OpStep, opCode, closeCode, push, List.append_assoc, List.cons_append, List.nil_append]

theorem OpStep.get (t v : Nat) (c m c' : List Nat) (ht : t = 14)
    (hm : m = push (push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x14) 0x58) 0x48) 0x39) 0xF0) 0x72) 0x02) 0x0F) 0x0B)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (m) 0x48) 0x01) 0xC0) 0x48) 0x01) 0xC0) 0x48) 0x01) 0xF8) 0x8B) 0x00) 0x50) : OpStep t v c c' := by
  subst ht h hm
  simp only [OpStep, opCode, guarded, guardCode, getCode, checkCode, loadCode, push, List.length_append,
    List.length_cons, List.length_nil, Nat.reduceAdd, List.append_assoc, List.cons_append, List.nil_append]

theorem OpStep.wadd (t v : Nat) (c c' : List Nat) (ht : t = 15)
    (h : c' = push (push (push (push (push (push (push (push (push (push (push (push (c) 0x4D) 0x85) 0xDB) 0x75) 0x07) 0x41) 0x5A) 0x58) 0x4C) 0x01) 0xD0) 0x50) : OpStep t v c c' := by
  subst ht h
  simp only [OpStep, opCode, guarded, guardCode, waddCode, push, List.length_append,
    List.length_cons, List.length_nil, Nat.reduceAdd, List.append_assoc, List.cons_append, List.nil_append]

theorem len_eq (t : List Nat) : len t = t.length := by
  induction t with
  | nil => rfl
  | cons x t ih => show (len t).succ = t.length + 1; rw [ih]

theorem getD_eq (t : List Nat) (n d : Nat) : getD t n d = t.getD n d := by
  induction t generalizing n with
  | nil => rfl
  | cons x t ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

def exprCode : List Bool → Expr → List Nat
  | _, .const k => guarded (constCode k)
  | _, .param i => guarded (paramCode i)
  | s, .add a b => exprCode s a ++ exprCode (false :: s) b ++ guarded addCode
  | s, .sub a b => exprCode s a ++ exprCode (false :: s) b ++ guarded subCode
  | s, .cmp op a b => exprCode s a ++ exprCode (false :: s) b ++ guarded (setCode (setOp op.index))
  | s, .ite c a b => exprCode s c ++ ifCode ++ exprCode s a ++ elseCode ++ exprCode s b ++ fiCode
  | s, .letE e body => exprCode s e ++ exprCode (true :: s) body ++ guarded secondCode
  | s, .var i => guarded (varCode ((slotOf s i).getD 0))
  | s, .fold count init body => exprCode s count ++ exprCode (false :: s) init ++ guarded setupCode ++
      (enterCode ++ nextCode ++ exprCode (false :: true :: true :: false :: s) body ++ closeCode)
  | s, .get i => exprCode s i ++ guarded getCode
  | s, .wadd a b => exprCode s a ++ exprCode (false :: s) b ++ guarded waddCode

def Expr.size : Expr → Nat
  | .const _ => 1
  | .param _ => 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .cmp _ a b => a.size + b.size + 1
  | .ite c a b => c.size + a.size + b.size + 3
  | .letE e body => e.size + body.size + 1
  | .var _ => 1
  | .fold count init body => count.size + init.size + body.size + 4
  | .get i => i.size + 1
  | .wadd a b => a.size + b.size + 1

theorem size_pos (e : Expr) : 0 < e.size := by
  cases e <;> simp [Expr.size]

/-- The code of a whole program, read off the two slices in step. -/
def zipCode : List Nat → List Nat → List Nat
  | t :: ts, v :: vs => opCode t v ++ zipCode ts vs
  | _, _ => []

theorem zipCode_append (ta va tb vb : List Nat) (h : ta.length = va.length) :
    zipCode (ta ++ tb) (va ++ vb) = zipCode ta va ++ zipCode tb vb := by
  induction ta generalizing va with
  | nil =>
    cases va with
    | nil => rfl
    | cons v va => cases h
  | cons t ta ih =>
    cases va with
    | nil => cases h
    | cons v va =>
      show opCode t v ++ zipCode (ta ++ tb) (va ++ vb) =
        opCode t v ++ zipCode ta va ++ zipCode tb vb
      rw [ih va (Nat.succ.inj h), List.append_assoc]

theorem encodes_length {sh : List Bool} {e : Expr} {ta va : List Nat} (h : Encodes sh e ta va) :
    ta.length = e.size ∧ va.length = e.size ∧ zipCode ta va = exprCode sh e := by
  induction h with
  | const k => exact ⟨rfl, rfl, List.append_nil _⟩
  | param i => exact ⟨rfl, rfl, List.append_nil _⟩
  | add x _ _ iha ihb =>
    obtain ⟨la, ma, ca⟩ := iha
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, la, lb]
    · simp only [List.length_append, List.length_singleton, Expr.size, ma, mb]
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by rw [la, ma]), ca, cb]
      show _ ++ (guarded addCode ++ []) = _
      rw [List.append_nil]; rfl
  | wadd x _ _ iha ihb =>
    obtain ⟨la, ma, ca⟩ := iha
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, la, lb]
    · simp only [List.length_append, List.length_singleton, Expr.size, ma, mb]
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by rw [la, ma]), ca, cb]
      show _ ++ (guarded waddCode ++ []) = _
      rw [List.append_nil]; rfl
  | sub x _ _ iha ihb =>
    obtain ⟨la, ma, ca⟩ := iha
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, la, lb]
    · simp only [List.length_append, List.length_singleton, Expr.size, ma, mb]
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by rw [la, ma]), ca, cb]
      show _ ++ (guarded subCode ++ []) = _
      rw [List.append_nil]; rfl
  | cmp op _ _ iha ihb =>
    obtain ⟨la, ma, ca⟩ := iha
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, la, lb]
    · simp only [List.length_append, List.length_singleton, Expr.size, ma, mb]
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by rw [la, ma]), ca, cb]
      show _ ++ (guarded (setCode (setOp op.index)) ++ []) = _
      rw [List.append_nil]; rfl
  | ite x y z _ _ _ ihc iha ihb =>
    obtain ⟨lc, mc, cc⟩ := ihc
    obtain ⟨la, ma, ca⟩ := iha
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, lc, la, lb]; omega
    · simp only [List.length_append, List.length_singleton, Expr.size, mc, ma, mb]; omega
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_singleton, lc, mc, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_singleton, lc, mc, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_singleton, lc, mc, la, ma]),
        zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_singleton, lc, mc, la, ma]),
        zipCode_append _ _ _ _ (by simp only [lc, mc]), cc, ca, cb]
      show exprCode _ _ ++ (ifCode ++ []) ++ exprCode _ _ ++ (elseCode ++ []) ++ exprCode _ _ ++
        (fiCode ++ []) = _
      simp only [List.append_nil]; rfl
  | letE x _ _ iha ihb =>
    obtain ⟨la, ma, ca⟩ := iha
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, la, lb]
    · simp only [List.length_append, List.length_singleton, Expr.size, ma, mb]
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, la, ma, lb, mb]),
        zipCode_append _ _ _ _ (by rw [la, ma]), ca, cb]
      show _ ++ (guarded secondCode ++ []) = _
      rw [List.append_nil]; rfl
  | @var sh i k hk =>
    refine ⟨rfl, rfl, ?_⟩
    show guarded (varCode k) ++ [] = guarded (varCode ((slotOf sh i).getD 0))
    rw [List.append_nil, hk]
    rfl
  | fold w x y z _ _ _ ihc ihi ihb =>
    obtain ⟨lc, mc, cc⟩ := ihc
    obtain ⟨li, mi, ci⟩ := ihi
    obtain ⟨lb, mb, cb⟩ := ihb
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Expr.size, lc, li, lb]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil, Expr.size, mc, mi, mb]; omega
    · rw [zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, lc, mc, li, mi, lb, mb]),
        zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, lc, mc, li, mi, lb, mb]),
        zipCode_append _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, lc, mc, li, mi]),
        zipCode_append _ _ _ _ (by simp only [lc, mc]), cc, ci, cb]
      show exprCode _ _ ++ exprCode _ _ ++ (guarded setupCode ++ (enterCode ++ (nextCode ++ []))) ++
        exprCode _ _ ++ (closeCode ++ []) = _
      simp only [exprCode, List.append_nil, List.append_assoc]
  | get x _ ihi =>
    obtain ⟨li, mi, ci⟩ := ihi
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Expr.size, li]
    · simp only [List.length_append, List.length_singleton, Expr.size, mi]
    · rw [zipCode_append _ _ _ _ (by rw [li, mi]), ci]
      show _ ++ (guarded getCode ++ []) = _
      rw [List.append_nil]; rfl

theorem zipCode_take (tags vals : List Nat) (h : tags.length = vals.length) (n : Nat)
    (hn : n ≤ tags.length) : codeOf tags vals n = prologue ++ zipCode (tags.take n) (vals.take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnt : n < tags.length := by omega
    have hnv : n < vals.length := by omega
    rw [codeOf, ih (by omega), List.take_add_one, List.take_add_one,
      zipCode_append _ _ _ _ (by rw [List.length_take, List.length_take, h]),
      getD_eq, getD_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hnt, List.getElem?_eq_getElem hnv]
    show _ = prologue ++ (_ ++ (opCode _ _ ++ []))
    rw [List.append_nil, List.append_assoc]; rfl


theorem storeLE_perm (m : Mem) (a v n : Nat) : (storeLE m a v n).perm = m.perm := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih => rw [storeLE, ih]; rfl

theorem set_val (m : Mem) (a v x : Nat) : (m.set a v).val x = if x = a then v else m.val x := by
  show (bif Nat.beq x a then v else m.val x) = _
  cases h : Nat.beq x a
  · have : x ≠ a := fun e => by rw [e, Nat.beq_refl] at h; cases h
    rw [Bool.cond_false, ite_eq_right this]
  · rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true h)]

theorem storeLE_val_outside (m : Mem) (a v n x : Nat) (h : x < a ∨ a + n ≤ x) :
    (storeLE m a v n).val x = m.val x := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [storeLE, ih _ _ _ (by omega), set_val, ite_eq_right (by omega)]

theorem loadLE_congr (m m' : Mem) (a n : Nat)
    (h : ∀ x, a ≤ x → x < a + n → m.val x = m'.val x) : loadLE m a n = loadLE m' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [loadLE]
    rw [h a (by omega) (by omega), ih (a + 1) (fun x h1 h2 => h x (by omega) (by omega))]

/-- `Nat.mod_mul` without `Classical.choice`. -/
theorem mod_mul_nc (x a b : Nat) : x % (a * b) = x % a + a * (x / a % b) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp [Nat.mod_add_div]
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod (x / a) b
  have h3 : x % a < a := Nat.mod_lt _ ha
  have h4 : x / a % b < b := Nat.mod_lt _ hb
  have h5 : a * (x / a % b) + x % a < a * b := by
    have : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a h4
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have e : x = (x % a + a * (x / a % b)) + a * b * (x / a / b) := by
    have h6 : a * (b * (x / a / b) + x / a % b) + x % a = x := by rw [h2]; exact h1
    rw [Nat.mul_add, ← Nat.mul_assoc] at h6
    omega
  have h7 : x % (a * b) = ((x % a + a * (x / a % b)) + a * b * (x / a / b)) % (a * b) := by
    rw [← e]
  rw [h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem loadLE_storeLE_same (m : Mem) (a v n : Nat) : loadLE (storeLE m a v n) a n = v % 256 ^ n := by
  induction n generalizing m a v with
  | zero => simp [loadLE, Nat.mod_one]
  | succ n ih =>
    simp only [storeLE, loadLE]
    rw [ih, storeLE_val_outside _ _ _ _ _ (Or.inl (Nat.lt_succ_self a)), set_val, ite_eq_left rfl,
      Nat.mod_mod, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, mod_mul_nc]

theorem loadLE_storeLE_same8 (m : Mem) (a v : Nat) (h : v < two64) :
    loadLE (storeLE m a v 8) a 8 = v := by
  rw [loadLE_storeLE_same, Nat.mod_eq_of_lt h]

theorem accessFail_none (m : Mem) (ok : Perm → Bool) (a n : Nat)
    (h : ∀ x, a ≤ x → x < a + n → ok (m.perm x) = true) : accessFail m ok a n = none := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [accessFail]
    rw [h a (by omega) (by omega), Bool.cond_true]
    exact ih (a + 1) (fun x h1 h2 => h x (by omega) (by omega))

theorem checkAccess_none (m : Mem) (ok : Perm → Bool) (a n : Nat) (hn : a + n ≤ two64)
    (h : ∀ x, a ≤ x → x < a + n → ok (m.perm x) = true) : checkAccess m ok a n = none := by
  show (bif Nat.ble (a + n) two64 then accessFail m ok a n else some .fault) = none
  rw [Nat.ble_eq.mpr hn, Bool.cond_true]
  exact accessFail_none m ok a n h

theorem fetch_prefix (m : Mem) (ins : List Nat) (a n : Nat) (hn : ins.length ≤ n)
    (h : ∀ i (hi : i < ins.length), m.perm (a + i) = .rx ∧ m.val (a + i) = ins[i])
    (hb : ∀ b ∈ ins, b < 256) : ∃ t, fetchBytes m a n = ins ++ t := by
  induction ins generalizing a n with
  | nil => exact ⟨_, rfl⟩
  | cons x ins ih =>
    cases n with
    | zero => cases hn
    | succ n =>
      have h0 := h 0 (Nat.succ_pos _)
      rw [Nat.add_zero] at h0
      have hx : x < 256 := hb x List.mem_cons_self
      obtain ⟨t, ht⟩ := ih (a + 1) n (Nat.le_of_succ_le_succ hn)
        (fun i hi => by
          have := h (i + 1) (Nat.succ_lt_succ hi)
          simp only [List.getElem_cons_succ] at this
          rw [show a + (i + 1) = a + 1 + i by omega] at this
          exact this)
        (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      refine ⟨t, ?_⟩
      show (match m.perm a with
        | .rx => m.val a % 256 :: fetchBytes m (a + 1) n
        | _ => []) = _
      rw [h0.1]
      show m.val a % 256 :: fetchBytes m (a + 1) n = x :: (ins ++ t)
      have hv : m.val a = x := h0.2
      rw [hv, Nat.mod_eq_of_lt hx, ht]

/-! ## Registers -/

theorem reg_setReg_self (s : State) (r v : Nat) (h : r < s.regs.length) :
    (s.setReg r v).reg r = v := by
  show (s.regs.set r v).getD r 0 = v
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]
  rfl

theorem reg_setReg_ne (s : State) (r v r' : Nat) (h : r' ≠ r) : (s.setReg r v).reg r' = s.reg r' := by
  show (s.regs.set r v).getD r' 0 = s.regs.getD r' 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem regs_setReg (s : State) (r v : Nat) : (s.setReg r v).regs.length = s.regs.length := by
  show (s.regs.set r v).length = _
  rw [List.length_set]

theorem run_add (o : Oracle) (a b : Nat) (s : State) : run o (a + b) s = run o b (run o a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (step o s)

theorem step_stop (o : Oracle) (s : State) (h : s.status ≠ .running) : step o s = s := by
  unfold step
  split
  · next e => exact absurd e h
  · rfl

theorem run_stop (o : Oracle) (n : Nat) (s : State) (h : s.status ≠ .running) : run o n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => show run o n (step o s) = s; rw [step_stop o s h]; exact ih

/-! ## The flags of a comparison -/

theorem blt_false {x y : Nat} (h : Nat.blt x y = false) : y ≤ x := by
  rcases Nat.lt_or_ge x y with h' | h'
  · rw [Nat.blt_eq.mpr h'] at h; cases h
  · exact h'

theorem ble_false {x y : Nat} (h : y < x) : Nat.ble x y = false := by
  cases h' : Nat.ble x y
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true h') (by omega)

theorem blt_false' {x y : Nat} (h : y ≤ x) : Nat.blt x y = false := by
  cases h' : Nat.blt x y
  · rfl
  · exact absurd (Nat.blt_eq.mp h') (by omega)

theorem beq_false {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases h' : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

/-- The zero flag of `x - y` is `x == y`. -/
theorem beq_diff_zero (x y : Nat) (hx : x < two64) (hy : y < two64) :
    Nat.beq ((x + two64 - y) % two64) 0 = Nat.beq x y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · rw [Nat.mod_eq_of_lt (by omega), beq_false (by omega : x + two64 - y ≠ 0),
      beq_false (by omega : x ≠ y)]
  · subst h
    rw [show x + two64 - x = two64 by omega, Nat.mod_self, Nat.beq_refl x]
    rfl
  · rw [show x + two64 - y = x - y + two64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      beq_false (by omega : x - y ≠ 0), beq_false (by omega : x ≠ y)]

/-- After `cmp rax, r10`, the condition of `setOp op.index` is `op`. -/
theorem test_setOp (op : Cmp) (x y : Nat) (hx : x < two64) (hy : y < two64) :
    (subF .s64 x y).2.test (setOp op.index - 0x90) = some (op.holds x y) := by
  have hm : x % two64 = x := Nat.mod_eq_of_lt hx
  have hn : y % two64 = y := Nat.mod_eq_of_lt hy
  have hcf : (subF .s64 x y).2.cf = some (Nat.blt x y) := by
    show some (Nat.blt (x % two64) (y % two64)) = _
    rw [hm, hn]
  have hzf : (subF .s64 x y).2.zf = some (Nat.beq x y) := by
    show some (Nat.beq ((x % two64 + two64 - y % two64) % two64) 0) = _
    rw [hm, hn, beq_diff_zero x y hx hy]
  have hor : (Nat.blt x y || Nat.beq x y) = Nat.ble x y := by
    rcases Nat.lt_trichotomy x y with h | h | h
    · rw [Nat.blt_eq.mpr h, Nat.ble_eq.mpr (Nat.le_of_lt h)]; rfl
    · subst h; rw [Nat.beq_refl, Nat.ble_eq.mpr (Nat.le_refl x), Bool.or_true]
    · rw [blt_false' (Nat.le_of_lt h), beq_false (by omega : x ≠ y), ble_false h]; rfl
  cases op
  · show (subF .s64 x y).2.cf = some (Nat.blt x y)
    exact hcf
  · show opt2 (fun c z => c || z) (subF .s64 x y).2.cf (subF .s64 x y).2.zf = some (Nat.ble x y)
    rw [hcf, hzf, ← hor]; rfl
  · show (match opt2 (fun c z => c || z) (subF .s64 x y).2.cf (subF .s64 x y).2.zf with
      | some v => some (!v)
      | none => none) = some (Nat.blt y x)
    rw [hcf, hzf]
    show some (!(Nat.blt x y || Nat.beq x y)) = some (Nat.blt y x)
    rw [hor]
    rcases Nat.lt_or_ge y x with h | h
    · rw [ble_false h, Nat.blt_eq.mpr h]; rfl
    · rw [Nat.ble_eq.mpr h, blt_false' h]; rfl
  · show (match (subF .s64 x y).2.cf with
      | some v => some (!v)
      | none => none) = some (Nat.ble y x)
    rw [hcf]
    show some (!Nat.blt x y) = some (Nat.ble y x)
    rcases Nat.lt_or_ge x y with h | h
    · rw [Nat.blt_eq.mpr h, ble_false h]; rfl
    · rw [blt_false' h, Nat.ble_eq.mpr h]; rfl
  · show (subF .s64 x y).2.zf = some (Nat.beq x y)
    exact hzf
  · show (match (subF .s64 x y).2.zf with
      | some v => some (!v)
      | none => none) = some (!Nat.beq x y)
    rw [hzf]

/-! ## The invariant of a run -/

/-- `stk` is on the stack, its head at `a`. -/
def Stack (m : Mem) : Nat → List Nat → Prop
  | _, [] => True
  | a, v :: vs => loadLE m a 8 = v ∧ Stack m (a + 8) vs

theorem Stack.congr {m m' : Mem} {a : Nat} {stk : List Nat} (h : Stack m a stk)
    (hv : ∀ x, a ≤ x → m'.val x = m.val x) : Stack m' a stk := by
  induction stk generalizing a with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih h.2 (fun x hx => hv x (by omega))⟩
    rw [loadLE_congr m' m a 8 (fun x h1 _ => hv x h1)]
    exact h.1

theorem Stack.get {m : Mem} {a : Nat} {stk : List Nat} (h : Stack m a stk) {k v : Nat}
    (hk : stk[k]? = some v) : loadLE m (a + 8 * k) 8 = v := by
  induction stk generalizing a k with
  | nil => cases hk
  | cons x stk ih =>
    cases k with
    | zero =>
      rw [List.getElem?_cons_zero] at hk
      injection hk with hk
      exact hk ▸ h.1
    | succ k =>
      rw [List.getElem?_cons_succ] at hk
      rw [show a + 8 * (k + 1) = a + 8 + 8 * k by omega]
      exact ih h.2 hk

/-- The bound values of a stack of shape `s`, innermost first. -/
def boundVals : List Bool → List Nat → List Nat
  | true :: s, v :: stk => v :: boundVals s stk
  | false :: s, _ :: stk => boundVals s stk
  | _, _ => []

/-- `stk` has shape `s` at its top and `env` are its bound values. -/
def Fits (s : List Bool) (env stk : List Nat) : Prop := s.length ≤ stk.length ∧ boundVals s stk = env

theorem Fits.push {s : List Bool} {env stk : List Nat} (h : Fits s env stk) (x : Nat) :
    Fits (false :: s) env (x :: stk) := ⟨Nat.succ_le_succ h.1, h.2⟩

theorem Fits.bind {s : List Bool} {env stk : List Nat} (h : Fits s env stk) (x : Nat) :
    Fits (true :: s) (x :: env) (x :: stk) := ⟨Nat.succ_le_succ h.1, congrArg (x :: ·) h.2⟩

/-- The offset of a bound value finds it. -/
theorem slot_get (s : List Bool) (i k : Nat) (stk : List Nat) (hk : slotOf s i = some k)
    (hl : s.length ≤ stk.length) : stk[k]? = (boundVals s stk)[i]? ∧ k < stk.length := by
  induction s generalizing i k stk with
  | nil => cases hk
  | cons b s ih =>
    cases stk with
    | nil => cases hl
    | cons v stk =>
      have hl' : s.length ≤ stk.length := Nat.le_of_succ_le_succ hl
      cases b with
      | false =>
        simp only [slotOf, Option.map_eq_some_iff] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        have := ih i j stk hj hl'
        exact ⟨by simpa [boundVals] using this.1, Nat.succ_lt_succ this.2⟩
      | true =>
        cases i with
        | zero =>
          simp only [slotOf] at hk
          injection hk with hk
          subst hk
          exact ⟨rfl, Nat.zero_lt_succ _⟩
        | succ i =>
          simp only [slotOf, Option.map_eq_some_iff] at hk
          obtain ⟨j, hj, rfl⟩ := hk
          have := ih i j stk hj hl'
          exact ⟨by simpa [boundVals] using this.1, Nat.succ_lt_succ this.2⟩

/-- The state of a run that began at `s0`, at offset `off` of the code with `stk` pushed. -/
structure Inv (addr depth : Nat) (s0 s : State) (off : Nat) (stk : List Nat) : Prop where
  running : s.status = .running
  rip : s.rip = addr + off
  regs : s.regs.length = 16
  sp : s.reg 4 + 8 * stk.length = s0.reg 4
  deep : 8 * stk.length ≤ depth
  frame : ∀ r, r ≠ 0 → r ≠ 4 → r ≠ 10 → s.reg r = s0.reg r
  perm : s.mem.perm = s0.mem.perm
  outside : ∀ a, a < s0.reg 4 - depth ∨ s0.reg 4 ≤ a → s.mem.val a = s0.mem.val a
  stack : Stack s.mem (s.reg 4) stk
  slot : s.retSlot = s0.retSlot
  trace : s.trace = s0.trace

section Run

variable {code args : List Nat} {addr depth : Nat} {s0 : State}
variable (h0 : AtEntry code args addr depth s0) (hb : ∀ b ∈ code, b < 256) (o : Oracle)

include h0 hb in
/-- One step at an instruction of the code. -/
theorem step_at {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    {i : Instr} (hdec : decode ins = some (i, ins.length)) (hlen : ins.length ≤ 15) :
    step o s = exec o i (addr + off + ins.length) s := by
  have hcl : off + ins.length ≤ code.length := by
    rw [hcode, List.length_append, List.length_append, hoff]; omega
  have hat : ∀ j (hj : j < ins.length),
      s.mem.perm (addr + off + j) = .rx ∧ s.mem.val (addr + off + j) = ins[j] := by
    intro j hj
    have hj' : off + j < code.length := by omega
    have hcb := h0.codeByte (off + j) hj'
    have hget : code[off + j] = ins[j] := by
      subst hcode hoff
      rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1; omega
    rw [hget, ← Nat.add_assoc] at hcb
    refine ⟨by rw [h.perm]; exact hcb.1, ?_⟩
    rw [h.outside (addr + off + j) ?_]
    · exact hcb.2
    · -- a code byte is not a stack byte
      rcases Nat.lt_or_ge (addr + off + j) (s0.reg 4 - depth) with hlt | hge
      · exact Or.inl hlt
      · rcases Nat.lt_or_ge (addr + off + j) (s0.reg 4) with hlt' | hge'
        · have hrw := h0.stack (addr + off + j) hge (by omega)
          rw [hcb.1] at hrw
          cases hrw
        · exact Or.inr hge'
  have hbs : ∀ b ∈ ins, b < 256 := fun b hb' => hb b (by
    rw [hcode]; exact List.mem_append_left _ (List.mem_append_right _ hb'))
  obtain ⟨t, ht⟩ := fetch_prefix s.mem ins (addr + off) 15 hlen hat hbs
  have hf : decode (fetchBytes s.mem s.rip 15) = some (i, ins.length) := by
    rw [h.rip, ht]; exact decode_append t hdec
  have hnext : (s.rip + ins.length) % two64 = addr + off + ins.length := by
    have := h0.codeEnd
    rw [h.rip, Nat.mod_eq_of_lt (by omega)]
  unfold step
  split
  · rw [hf]
    show exec o i ((s.rip + ins.length) % two64) s = _
    rw [hnext]
  · next e => exact absurd h.running e

include h0 in
theorem sp_bounds {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk) :
    s.reg 4 + 8 < two64 := by
  have := h.sp
  have := h0.top
  omega

include h0 in
/-- Pushing `v`. -/
theorem inv_push {s : State} {off off' v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    (hv : v < two64) (hd : 8 * (stk.length + 1) ≤ depth) :
    Inv addr depth s0 (pushVal v (addr + off') s) off' (v :: stk) := by
  have hsp := h.sp
  have htop := h0.top
  have hroom := h0.room
  have h8 : 8 ≤ s.reg 4 := by omega
  have hlt := sp_bounds h0 h
  have ha : (two64 - 8 + s.reg 4) % two64 = s.reg 4 - 8 := by
    have : two64 - 8 + s.reg 4 = two64 + (s.reg 4 - 8) := by
      unfold two64; omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hrw : ∀ x, s.reg 4 - 8 ≤ x → x < s.reg 4 - 8 + 8 → (s.mem.perm x).writable = true := by
    intro x h1 h2
    rw [h.perm, h0.stack x (by omega) (by omega)]
    rfl
  have hc : checkAccess s.mem Perm.writable (s.reg 4 - 8) 8 = none :=
    checkAccess_none _ _ _ _ (by omega) hrw
  have hp : pushVal v (addr + off') s =
      { s.setReg 4 (s.reg 4 - 8) with mem := storeLE s.mem (s.reg 4 - 8) v 8, rip := addr + off' } := by
    unfold pushVal
    simp only [ha]
    rw [hc]
  have h4 : (4 : Nat) < s.regs.length := by rw [h.regs]; omega
  rw [hp]
  refine ⟨h.running, rfl, ?_, ?_, hd, ?_, ?_, ?_, ?_, h.slot, h.trace⟩
  · show (s.setReg 4 (s.reg 4 - 8)).regs.length = 16
    rw [regs_setReg, h.regs]
  · show (s.setReg 4 (s.reg 4 - 8)).reg 4 + 8 * (stk.length + 1) = s0.reg 4
    rw [reg_setReg_self _ _ _ h4]; omega
  · intro r r0 r4 r10
    show (s.setReg 4 (s.reg 4 - 8)).reg r = s0.reg r
    rw [reg_setReg_ne _ _ _ _ r4]; exact h.frame r r0 r4 r10
  · show (storeLE s.mem (s.reg 4 - 8) v 8).perm = s0.mem.perm
    rw [storeLE_perm]; exact h.perm
  · intro x hx
    show (storeLE s.mem (s.reg 4 - 8) v 8).val x = s0.mem.val x
    rw [storeLE_val_outside _ _ _ _ _ (by omega)]; exact h.outside x hx
  · show Stack (storeLE s.mem (s.reg 4 - 8) v 8) ((s.setReg 4 (s.reg 4 - 8)).reg 4) (v :: stk)
    rw [reg_setReg_self _ _ _ h4]
    refine ⟨loadLE_storeLE_same8 _ _ _ hv, ?_⟩
    have he : s.reg 4 - 8 + 8 = s.reg 4 := by omega
    rw [he]
    exact h.stack.congr (fun x hx => storeLE_val_outside _ _ _ _ _ (Or.inr (by omega)))

include h0 in
/-- Popping the top of the stack into `r`, which is rax or r10. -/
theorem inv_pop {s : State} {off off' r v : Nat} {stk : List Nat}
    (h : Inv addr depth s0 s off (v :: stk)) (hr : r = 0 ∨ r = 10) :
    Inv addr depth s0 (pop r (addr + off') s) off' stk ∧ (pop r (addr + off') s).reg r = v ∧
      ∀ r', r' ≠ r → r' ≠ 4 → (pop r (addr + off') s).reg r' = s.reg r' := by
  have hsp : s.reg 4 + 8 * (stk.length + 1) = s0.reg 4 := h.sp
  have htop := h0.top
  have hroom := h0.room
  have hdeep : 8 * (stk.length + 1) ≤ depth := h.deep
  have hrd : ∀ x, s.reg 4 ≤ x → x < s.reg 4 + 8 → (s.mem.perm x).readable = true := by
    intro x h1 h2
    rw [h.perm, h0.stack x (by omega) (by omega)]; rfl
  have hc : checkAccess s.mem Perm.readable (s.reg 4) 8 = none :=
    checkAccess_none _ _ _ _ (by omega) hrd
  have hload : loadLE s.mem (s.reg 4) 8 = v := h.stack.1
  have hp : pop r (addr + off') s =
      { ((s.setReg 4 ((s.reg 4 + 8) % two64)).setReg r v) with rip := addr + off' } := by
    unfold pop
    simp only [hc, hload]
    rfl
  have hm : (s.reg 4 + 8) % two64 = s.reg 4 + 8 := Nat.mod_eq_of_lt (by omega)
  have h4 : (4 : Nat) < s.regs.length := by rw [h.regs]; omega
  have hr4 : r ≠ 4 := by rcases hr with rfl | rfl <;> omega
  have hrl : r < (s.setReg 4 (s.reg 4 + 8)).regs.length := by
    rw [regs_setReg, h.regs]; rcases hr with rfl | rfl <;> omega
  rw [hp, hm]
  refine ⟨⟨h.running, rfl, ?_, ?_, by omega, ?_, h.perm, h.outside, ?_, h.slot, h.trace⟩, ?_, ?_⟩
  · show ((s.setReg 4 (s.reg 4 + 8)).setReg r v).regs.length = 16
    rw [regs_setReg, regs_setReg, h.regs]
  · show ((s.setReg 4 (s.reg 4 + 8)).setReg r v).reg 4 + 8 * stk.length = s0.reg 4
    rw [reg_setReg_ne _ _ _ _ (Ne.symm hr4), reg_setReg_self _ _ _ h4]; omega
  · intro r' r0 r4 r10
    have : r' ≠ r := by rcases hr with rfl | rfl <;> assumption
    show ((s.setReg 4 (s.reg 4 + 8)).setReg r v).reg r' = s0.reg r'
    rw [reg_setReg_ne _ _ _ _ this, reg_setReg_ne _ _ _ _ r4]; exact h.frame r' r0 r4 r10
  · show Stack s.mem (((s.setReg 4 (s.reg 4 + 8)).setReg r v).reg 4) stk
    rw [reg_setReg_ne _ _ _ _ (Ne.symm hr4), reg_setReg_self _ _ _ h4]; exact h.stack.2
  · show ((s.setReg 4 (s.reg 4 + 8)).setReg r v).reg r = v
    exact reg_setReg_self _ _ _ hrl
  · intro r' hr' r4
    show ((s.setReg 4 (s.reg 4 + 8)).setReg r v).reg r' = s.reg r'
    rw [reg_setReg_ne _ _ _ _ hr', reg_setReg_ne _ _ _ _ r4]

/-! ## The instructions of the code -/

include h0 hb in
theorem do_push {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    {r v : Nat} (hdec : decode ins = some (.push r, ins.length)) (hlen : ins.length ≤ 15)
    (hr : s.reg r = v) (hv : v < two64) (hd : 8 * (stk.length + 1) ≤ depth) :
    Inv addr depth s0 (step o s) (off + ins.length) (v :: stk) := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  show Inv addr depth s0 (pushVal (s.reg r) (addr + off + ins.length) s) (off + ins.length) (v :: stk)
  rw [hr, Nat.add_assoc]
  exact inv_push h0 h hv hd

include h0 hb in
theorem do_pop {s : State} {off v r : Nat} {stk : List Nat} (h : Inv addr depth s0 s off (v :: stk))
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.pop r, ins.length)) (hlen : ins.length ≤ 15) (hr : r = 0 ∨ r = 10) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg r = v ∧
      ∀ r', r' ≠ r → r' ≠ 4 → (step o s).reg r' = s.reg r' := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  show Inv addr depth s0 (pop r (addr + off + ins.length) s) (off + ins.length) stk ∧
    (pop r (addr + off + ins.length) s).reg r = v ∧
    ∀ r', r' ≠ r → r' ≠ 4 → (pop r (addr + off + ins.length) s).reg r' = s.reg r'
  rw [Nat.add_assoc]
  exact inv_pop h0 h hr

/-- Setting rax or r10 keeps the invariant. -/
theorem inv_set {s : State} {off off' r v : Nat} {stk : List Nat} {f : Flags}
    (h : Inv addr depth s0 s off stk) (hr : r = 0 ∨ r = 10) :
    Inv addr depth s0 { s.setReg r v with rip := addr + off', flags := f } off' stk := by
  have hr4 : (4 : Nat) ≠ r := by rcases hr with rfl | rfl <;> omega
  refine ⟨h.running, rfl, ?_, ?_, h.deep, ?_, h.perm, h.outside, ?_, h.slot, h.trace⟩
  · show (s.setReg r v).regs.length = 16
    rw [regs_setReg, h.regs]
  · show (s.setReg r v).reg 4 + 8 * stk.length = s0.reg 4
    rw [reg_setReg_ne _ _ _ _ hr4]; exact h.sp
  · intro r' r0 r4 r10
    have : r' ≠ r := by rcases hr with rfl | rfl <;> assumption
    show (s.setReg r v).reg r' = s0.reg r'
    rw [reg_setReg_ne _ _ _ _ this]; exact h.frame r' r0 r4 r10
  · show Stack s.mem ((s.setReg r v).reg 4) stk
    rw [reg_setReg_ne _ _ _ _ hr4]; exact h.stack

theorem reg_withRip (s : State) (a : Nat) (f : Flags) (r : Nat) :
    ({ s with rip := a, flags := f } : State).reg r = s.reg r := rfl

include h0 hb in
theorem do_movImm {s : State} {off v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.movRI .s64 0 v, ins.length)) (hlen : ins.length ≤ 15)
    (hv : v < two64) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg 0 = v := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have he : exec o (.movRI .s64 0 v) (addr + off + ins.length) s =
      { s.setReg 0 v with rip := addr + (off + ins.length), flags := s.flags } := by
    show adv (addr + off + ins.length) (s.setReg 0 (v % two64)) = _
    rw [Nat.mod_eq_of_lt hv, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_⟩
  show (s.setReg 0 v).reg 0 = v
  exact reg_setReg_self _ _ _ (by rw [h.regs]; omega)

include h0 hb in
/-- `add rax, r`: the sum and the carry. -/
theorem do_add {s : State} {off x y r : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.aluRR .add .s64 0 r, ins.length)) (hlen : ins.length ≤ 15)
    (hx : s.reg 0 = x) (hy : s.reg r = y) (hxb : x < two64) (hyb : y < two64) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg 0 = (x + y) % two64 ∧
      (step o s).flags.cf = some (Nat.ble two64 (x + y)) := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hr0 : (0 : Nat) < s.regs.length := by rw [h.regs]; omega
  have hm : x % two64 = x := Nat.mod_eq_of_lt hxb
  have hn : y % two64 = y := Nat.mod_eq_of_lt hyb
  have he : exec o (.aluRR .add .s64 0 r) (addr + off + ins.length) s =
      { s.setReg 0 ((x + y) % two64) with rip := addr + (off + ins.length),
                                           flags := (addF .s64 x y).2 } := by
    show adv (addr + off + ins.length)
      { s.setReg 0 ((addF .s64 (s.reg 0) (s.reg r)).1 % two64) with
        flags := (addF .s64 (s.reg 0) (s.reg r)).2 } = _
    rw [hx, hy]
    have : (addF .s64 x y).1 % two64 = (x + y) % two64 := by
      show (x % two64 + y % two64) % two64 % two64 = (x + y) % two64
      rw [hm, hn, Nat.mod_mod]
    rw [this, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_, ?_⟩
  · show (s.setReg 0 ((x + y) % two64)).reg 0 = (x + y) % two64
    exact reg_setReg_self _ _ _ hr0
  · show some (Nat.ble two64 (x % two64 + y % two64)) = _
    rw [hm, hn]

include h0 hb in
/-- `sub rax, r10`: the difference and the borrow. -/
theorem do_sub {s : State} {off x y : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.aluRR .sub .s64 0 10, ins.length)) (hlen : ins.length ≤ 15)
    (hx : s.reg 0 = x) (hy : s.reg 10 = y) (hxb : x < two64) (hyb : y < two64) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧
      (step o s).reg 0 = (x + two64 - y) % two64 ∧ (step o s).flags.cf = some (Nat.blt x y) := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hr0 : (0 : Nat) < s.regs.length := by rw [h.regs]; omega
  have hm : x % two64 = x := Nat.mod_eq_of_lt hxb
  have hn : y % two64 = y := Nat.mod_eq_of_lt hyb
  have he : exec o (.aluRR .sub .s64 0 10) (addr + off + ins.length) s =
      { s.setReg 0 ((x + two64 - y) % two64) with rip := addr + (off + ins.length),
                                                  flags := (subF .s64 x y).2 } := by
    show adv (addr + off + ins.length)
      { s.setReg 0 ((subF .s64 (s.reg 0) (s.reg 10)).1 % two64) with
        flags := (subF .s64 (s.reg 0) (s.reg 10)).2 } = _
    rw [hx, hy]
    have : (subF .s64 x y).1 % two64 = (x + two64 - y) % two64 := by
      show (x % two64 + two64 - y % two64) % two64 % two64 = (x + two64 - y) % two64
      rw [hm, hn, Nat.mod_mod]
    rw [this, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_, ?_⟩
  · show (s.setReg 0 ((x + two64 - y) % two64)).reg 0 = (x + two64 - y) % two64
    exact reg_setReg_self _ _ _ hr0
  · show some (Nat.blt (x % two64) (y % two64)) = _
    rw [hm, hn]

include h0 hb in
/-- `cmp rax, r10`: the flags of the difference. -/
theorem do_cmp {s : State} {off x y : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.aluRR .cmp .s64 0 10, ins.length)) (hlen : ins.length ≤ 15)
    (hx : s.reg 0 = x) (hy : s.reg 10 = y) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).flags = (subF .s64 x y).2 := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have he : exec o (.aluRR .cmp .s64 0 10) (addr + off + ins.length) s =
      { s with rip := addr + (off + ins.length), flags := (subF .s64 x y).2 } := by
    show adv (addr + off + ins.length) { s with flags := (subF .s64 (s.reg 0) (s.reg 10)).2 } = _
    rw [hx, hy, Nat.add_assoc]
    rfl
  rw [he]
  exact ⟨⟨h.running, rfl, h.regs, h.sp, h.deep, h.frame, h.perm, h.outside, h.stack, h.slot, h.trace⟩,
    rfl⟩

include h0 hb in
/-- `setcc al`: the condition in the low byte of rax. -/
theorem do_setcc {s : State} {off cc : Nat} {c : Bool} {stk : List Nat}
    (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.setcc cc 0, ins.length)) (hlen : ins.length ≤ 15)
    (hc : s.flags.test cc = some c) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧
      (step o s).reg 0 % 256 = bif c then 1 else 0 := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hr0 : (0 : Nat) < s.regs.length := by rw [h.regs]; omega
  have he : exec o (.setcc cc 0) (addr + off + ins.length) s =
      { s.setReg 0 (mergeW .s8 (s.reg 0) (bif c then 1 else 0)) with
        rip := addr + (off + ins.length), flags := s.flags } := by
    show (match s.flags.test cc with
      | some c => adv (addr + off + ins.length) (s.setW .s8 0 (bif c then 1 else 0))
      | none => halt .stuck s) = _
    rw [hc, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_⟩
  show (s.setReg 0 (mergeW .s8 (s.reg 0) (bif c then 1 else 0))).reg 0 % 256 = _
  rw [reg_setReg_self _ _ _ hr0]
  show (s.reg 0 - s.reg 0 % 256 + (bif c then 1 else 0) % 256) % 256 = _
  cases c
  · show (s.reg 0 - s.reg 0 % 256 + 0) % 256 = 0
    omega
  · show (s.reg 0 - s.reg 0 % 256 + 1) % 256 = 1
    omega

include h0 hb in
/-- `movzx eax, al`: the low byte, zero-extended. -/
theorem do_movzx {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.movzxB 0 0, ins.length)) (hlen : ins.length ≤ 15) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg 0 = s.reg 0 % 256 := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hr0 : (0 : Nat) < s.regs.length := by rw [h.regs]; omega
  have he : exec o (.movzxB 0 0) (addr + off + ins.length) s =
      { s.setReg 0 (mergeW .s32 (s.reg 0) (s.reg 0 % 256)) with
        rip := addr + (off + ins.length), flags := s.flags } := by
    show adv (addr + off + ins.length) (s.setW .s32 0 (s.reg 0 % 256)) = _
    rw [Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_⟩
  show (s.setReg 0 (mergeW .s32 (s.reg 0) (s.reg 0 % 256))).reg 0 = _
  rw [reg_setReg_self _ _ _ hr0]
  show s.reg 0 % 256 % two32 = s.reg 0 % 256
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

/-- Moving `rip` keeps the invariant. -/
theorem inv_rip {s : State} {off off' : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk) :
    Inv addr depth s0 { s with rip := addr + off' } off' stk :=
  ⟨h.running, rfl, h.regs, h.sp, h.deep, h.frame, h.perm, h.outside, h.stack, h.slot, h.trace⟩

include h0 hb in
/-- `jnc +2`: over the `ud2` when the carry is clear. -/
theorem do_jnc {s : State} {off : Nat} {c : Bool} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ [0x73, 0x02, 0x0F, 0x0B] ++ post)
    (hoff : pre.length = off) (hc : s.flags.cf = some c) :
    Inv addr depth s0 (step o s) (bif c then off + 2 else off + 4) stk ∧
      ∀ r, (step o s).reg r = s.reg r := by
  have hdec : decode [0x73, 0x02] = some (.jcc 3 2, 2) := by rfl
  have hc' : code = pre ++ [0x73, 0x02] ++ ([0x0F, 0x0B] ++ post) := by
    rw [hcode]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [step_at h0 hb o h hc' hoff hdec (by decide)]
  have ht : s.flags.test 3 = some (!c) := by
    show (match s.flags.cf with | some v => some (!v) | none => none) = _
    rw [hc]
  have hlen : off + 4 ≤ code.length := by
    rw [hcode, List.length_append, List.length_append, hoff]; show off + 4 ≤ off + 4 + post.length
    omega
  have hrel : relTarget (addr + off + 2) 2 = addr + (off + 4) := by
    show (2 + (addr + off + 2)) % two64 = addr + (off + 4)
    have := h0.codeEnd
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  cases c
  · have he : exec o (.jcc 3 2) (addr + off + 2) s = { s with rip := addr + (off + 4) } := by
      show (match s.flags.test 3 with
        | some true => { s with rip := relTarget (addr + off + 2) 2 }
        | some false => adv (addr + off + 2) s
        | none => halt .stuck s) = _
      rw [ht]
      show { s with rip := relTarget (addr + off + 2) 2 } = _
      rw [hrel]
    show Inv addr depth s0 (exec o (.jcc 3 2) (addr + off + 2) s) (off + 4) stk ∧
      ∀ r, (exec o (.jcc 3 2) (addr + off + 2) s).reg r = s.reg r
    rw [he]; exact ⟨inv_rip h, fun _ => rfl⟩
  · have he : exec o (.jcc 3 2) (addr + off + 2) s = { s with rip := addr + (off + 2) } := by
      show (match s.flags.test 3 with
        | some true => { s with rip := relTarget (addr + off + 2) 2 }
        | some false => adv (addr + off + 2) s
        | none => halt .stuck s) = _
      rw [ht, Nat.add_assoc]
      rfl
    show Inv addr depth s0 (exec o (.jcc 3 2) (addr + off + 2) s) (off + 2) stk ∧
      ∀ r, (exec o (.jcc 3 2) (addr + off + 2) s).reg r = s.reg r
    rw [he]; exact ⟨inv_rip h, fun _ => rfl⟩

include h0 hb in
theorem do_ud2 {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ [0x0F, 0x0B] ++ post) (hoff : pre.length = off) :
    Traps code addr s0 (step o s) := by
  have hdec : decode [0x0F, 0x0B] = some (.ud2, 2) := by rfl
  rw [step_at h0 hb o h hcode hoff hdec (by decide)]
  have hlen : off < code.length := by
    rw [hcode, List.length_append, List.length_append, hoff]; show off < off + 2 + post.length; omega
  refine ⟨rfl, ?_, h.trace⟩
  show addr ≤ s.rip ∧ s.rip < addr + code.length
  have := h.rip
  exact ⟨by omega, by omega⟩

include h0 hb in
/-- `cmp rax, r`: only the flags change. -/
theorem do_cmpR {s : State} {off r x y : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.aluRR .cmp .s64 0 r, ins.length)) (hlen : ins.length ≤ 15)
    (hx : s.reg 0 = x) (hy : s.reg r = y) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).flags = (subF .s64 x y).2 ∧
      ∀ r', (step o s).reg r' = s.reg r' := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have he : exec o (.aluRR .cmp .s64 0 r) (addr + off + ins.length) s =
      { s with rip := addr + (off + ins.length), flags := (subF .s64 x y).2 } := by
    show adv (addr + off + ins.length) { s with flags := (subF .s64 (s.reg 0) (s.reg r)).2 } = _
    rw [hx, hy, Nat.add_assoc]
    rfl
  rw [he]
  exact ⟨⟨h.running, rfl, h.regs, h.sp, h.deep, h.frame, h.perm, h.outside, h.stack, h.slot, h.trace⟩,
    rfl, fun _ => rfl⟩

include h0 hb in
/-- `mov eax, [rax]`: four readable bytes, zero-extended. -/
theorem do_load32 {s : State} {off a v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.load .s32 0 0 0, ins.length)) (hlen : ins.length ≤ 15)
    (ha : s.reg 0 = a) (hfit : a + 4 ≤ two64)
    (hrd : ∀ x, a ≤ x → x < a + 4 → (s.mem.perm x).readable = true)
    (hv : loadLE s.mem a 4 = v) (hvb : v < 4294967296) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg 0 = v := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hc : checkAccess s.mem Perm.readable a 4 = none := checkAccess_none _ _ _ _ hfit hrd
  have hm : (0 + s.reg 0) % two64 = a := by
    rw [Nat.zero_add, ha]; exact Nat.mod_eq_of_lt (by omega)
  have he : exec o (.load .s32 0 0 0) (addr + off + ins.length) s =
      { s.setReg 0 v with rip := addr + (off + ins.length), flags := s.flags } := by
    show loadOp .s32 0 ((0 + s.reg 0) % two64) (addr + off + ins.length) s = _
    rw [hm]
    unfold loadOp
    simp only [show Sz.s32.bytes = 4 from rfl, hc, hv]
    show adv (addr + off + ins.length) (s.setReg 0 (v % 4294967296)) = _
    rw [Nat.mod_eq_of_lt hvb, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_⟩
  show (s.setReg 0 v).reg 0 = v
  exact reg_setReg_self _ _ _ (by rw [h.regs]; omega)

/-! ## The code of one node -/

theorem run_one (s : State) : run o 1 s = step o s := rfl

include h0 hb in
/-- `mov rax, [rax]` with rax on the stack: the value `k` down. -/
theorem do_load {s : State} {off k v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.load .s64 0 0 0, ins.length)) (hlen : ins.length ≤ 15)
    (hrax : s.reg 0 = s.reg 4 + 8 * k) (hkl : k < stk.length) (hk : stk[k]? = some v)
    (hv : v < two64) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg 0 = v := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hsp := h.sp
  have htop := h0.top
  have hroom := h0.room
  have hdeep := h.deep
  have hrd : ∀ x, s.reg 4 + 8 * k ≤ x → x < s.reg 4 + 8 * k + 8 →
      (s.mem.perm x).readable = true := by
    intro x h1 h2
    rw [h.perm, h0.stack x (by omega) (by omega)]; rfl
  have hc : checkAccess s.mem Perm.readable (s.reg 4 + 8 * k) 8 = none :=
    checkAccess_none _ _ _ _ (by omega) hrd
  have hm : (0 + s.reg 0) % two64 = s.reg 4 + 8 * k := by
    rw [Nat.zero_add, hrax]; exact Nat.mod_eq_of_lt (by omega)
  have he : exec o (.load .s64 0 0 0) (addr + off + ins.length) s =
      { s.setReg 0 v with rip := addr + (off + ins.length), flags := s.flags } := by
    show loadOp .s64 0 ((0 + s.reg 0) % two64) (addr + off + ins.length) s = _
    rw [hm]
    unfold loadOp
    simp only [show Sz.s64.bytes = 8 from rfl, hc, Stack.get h.stack hk]
    show adv (addr + off + ins.length) (s.setReg 0 (v % two64)) = _
    rw [Nat.mod_eq_of_lt hv, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h (Or.inl rfl), ?_⟩
  show (s.setReg 0 v).reg 0 = v
  exact reg_setReg_self _ _ _ (by rw [h.regs]; omega)

include h0 hb in
/-- `varCode k` pushes a copy of the value `k` down the stack. -/
theorem run_var {s : State} {off k v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ varCode k ++ post) (hoff : pre.length = off)
    (hkl : k < stk.length) (hk : stk[k]? = some v) (hv : v < two64)
    (hd : 8 * (stk.length + 1) ≤ depth) :
    Inv addr depth s0 (run o 7 s) (off + 26) (v :: stk) := by
  let mov : List Nat := [0x48, 0xB8, k % 256, k / 256 % 256, k / 65536 % 256, k / 16777216 % 256,
    k / 4294967296 % 256, k / 1099511627776 % 256, k / 281474976710656 % 256,
    k / 72057594037927936 % 256]
  have hsp := h.sp
  have htop := h0.top
  have hroom := h0.room
  have hdeep := h.deep
  have hdec : decode mov = some (.movRI .s64 0 k, mov.length) := by
    have he : decode mov = some (.movRI .s64 0 (k % 256 + 256 * (k / 256 % 256 + 256 *
        (k / 65536 % 256 + 256 * (k / 16777216 % 256 + 256 * (k / 4294967296 % 256 + 256 *
        (k / 1099511627776 % 256 + 256 * (k / 281474976710656 % 256 + 256 *
        (k / 72057594037927936 % 256 + 256 * 0)))))))), 10) := by rfl
    rw [he]
    have hk' : k < 18446744073709551616 := by
      have : two64 = 18446744073709551616 := rfl
      omega
    have : k % 256 + 256 * (k / 256 % 256 + 256 * (k / 65536 % 256 + 256 * (k / 16777216 % 256 +
        256 * (k / 4294967296 % 256 + 256 * (k / 1099511627776 % 256 + 256 *
        (k / 281474976710656 % 256 + 256 * (k / 72057594037927936 % 256 + 256 * 0))))))) = k := by
      omega
    rw [this]; rfl
  have dbl : decode [0x48, 0x01, 0xC0] = some (.aluRR .add .s64 0 0, 3) := by rfl
  have dsp : decode [0x48, 0x01, 0xE0] = some (.aluRR .add .s64 0 4, 3) := by rfl
  have dld : decode [0x48, 0x8B, 0x00] = some (.load .s64 0 0 0, 3) := by rfl
  have dpu : decode [0x50] = some (.push 0, 1) := by rfl
  have c1 : code = pre ++ mov ++ ([0x48, 0x01, 0xC0] ++ ([0x48, 0x01, 0xC0] ++ ([0x48, 0x01, 0xC0] ++
      ([0x48, 0x01, 0xE0] ++ ([0x48, 0x8B, 0x00] ++ ([0x50] ++ post)))))) := by
    rw [hcode]; simp only [varCode, mov, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h1, r1⟩ := do_movImm h0 hb o h c1 hoff hdec (by show (10 : Nat) ≤ 15; omega) (by omega)
  have c2 : code = (pre ++ mov) ++ [0x48, 0x01, 0xC0] ++ ([0x48, 0x01, 0xC0] ++ ([0x48, 0x01, 0xC0] ++
      ([0x48, 0x01, 0xE0] ++ ([0x48, 0x8B, 0x00] ++ ([0x50] ++ post))))) := by
    rw [c1]; simp only [List.append_assoc]
  have o2 : (pre ++ mov).length = off + 10 := by rw [List.length_append, hoff]; rfl
  obtain ⟨h2, r2, _⟩ := do_add h0 hb o h1 c2 o2 dbl (by show (3 : Nat) ≤ 15; omega) r1 r1
    (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show k + k < two64 by omega)] at r2
  have c3 : code = (pre ++ mov ++ [0x48, 0x01, 0xC0]) ++ [0x48, 0x01, 0xC0] ++ ([0x48, 0x01, 0xC0] ++
      ([0x48, 0x01, 0xE0] ++ ([0x48, 0x8B, 0x00] ++ ([0x50] ++ post)))) := by
    rw [c2]; simp only [List.append_assoc]
  have o3 : (pre ++ mov ++ [0x48, 0x01, 0xC0]).length = off + 13 := by
    rw [List.length_append, o2]; rfl
  obtain ⟨h3, r3, _⟩ := do_add h0 hb o h2 c3 o3 dbl (by show (3 : Nat) ≤ 15; omega) r2 r2
    (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show k + k + (k + k) < two64 by omega)] at r3
  have c4 : code = (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0]) ++ [0x48, 0x01, 0xC0] ++
      ([0x48, 0x01, 0xE0] ++ ([0x48, 0x8B, 0x00] ++ ([0x50] ++ post))) := by
    rw [c3]; simp only [List.append_assoc]
  have o4 : (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0]).length = off + 16 := by
    rw [List.length_append, o3]; rfl
  obtain ⟨h4, r4, _⟩ := do_add h0 hb o h3 c4 o4 dbl (by show (3 : Nat) ≤ 15; omega) r3 r3
    (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show k + k + (k + k) + (k + k + (k + k)) < two64 by omega)] at r4
  have c5 : code = (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0]) ++
      [0x48, 0x01, 0xE0] ++ ([0x48, 0x8B, 0x00] ++ ([0x50] ++ post)) := by
    rw [c4]; simp only [List.append_assoc]
  have o5 : (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0]).length =
      off + 19 := by
    rw [List.length_append, o4]; rfl
  have s4 := h4.sp
  obtain ⟨h5, r5, _⟩ := do_add h0 hb o h4 c5 o5 dsp (by show (3 : Nat) ≤ 15; omega) r4 rfl
    (by omega) (by omega)
  have s5 := h5.sp
  rw [Nat.mod_eq_of_lt (by omega)] at r5
  have c6 : code = (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++
      [0x48, 0x01, 0xE0]) ++ [0x48, 0x8B, 0x00] ++ ([0x50] ++ post) := by
    rw [c5]; simp only [List.append_assoc]
  have o6 : (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++
      [0x48, 0x01, 0xE0]).length = off + 22 := by
    rw [List.length_append, o5]; rfl
  obtain ⟨h6, r6⟩ := do_load h0 hb o h5 c6 o6 dld (by show (3 : Nat) ≤ 15; omega) (k := k) (v := v)
    (by rw [r5]; omega) hkl hk hv
  have c7 : code = (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++
      [0x48, 0x01, 0xE0] ++ [0x48, 0x8B, 0x00]) ++ [0x50] ++ post := by
    rw [c6]; simp only [List.append_assoc]
  have o7 : (pre ++ mov ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++ [0x48, 0x01, 0xC0] ++
      [0x48, 0x01, 0xE0] ++ [0x48, 0x8B, 0x00]).length = off + 25 := by
    rw [List.length_append, o6]; rfl
  exact do_push h0 hb o (r := 0) (v := v) h6 c7 o7 dpu (by decide) r6 hv hd

include h0 hb in
/-- `pop rax; pop r10; push rax`: the top value in place of the two. -/
theorem run_second (s : State) (x y : Nat) (stk pre post : List Nat)
    (hcode : code = pre ++ secondCode ++ post) (h : Inv addr depth s0 s pre.length (y :: x :: stk))
    (hyb : y < two64) :
    Inv addr depth s0 (run o 3 s) (pre.length + secondCode.length) (y :: stk) := by
  have hc1 : code = pre ++ [0x58] ++ ([0x41, 0x5A] ++ ([0x50] ++ post)) := by
    rw [hcode]; simp only [secondCode, List.append_assoc, List.cons_append, List.nil_append]
  have hdec1 : decode [0x58] = some (.pop 0, 1) := by rfl
  obtain ⟨h1, hr0, _⟩ := do_pop h0 hb o (r := 0) h hc1 rfl hdec1 (by decide) (Or.inl rfl)
  have hc2 : code = (pre ++ [0x58]) ++ [0x41, 0x5A] ++ ([0x50] ++ post) := by
    rw [hc1]; simp only [List.append_assoc]
  have hoff2 : (pre ++ [0x58]).length = pre.length + 1 := by rw [List.length_append]; rfl
  have hdec2 : decode [0x41, 0x5A] = some (.pop 10, 2) := by rfl
  obtain ⟨h2, _, hkeep⟩ := do_pop h0 hb o (r := 10) h1 hc2 hoff2 hdec2 (by decide) (Or.inr rfl)
  have hc3 : code = (pre ++ [0x58] ++ [0x41, 0x5A]) ++ [0x50] ++ post := by
    rw [hc2]; simp only [List.append_assoc]
  have hoff3 : (pre ++ [0x58] ++ [0x41, 0x5A]).length = pre.length + 3 := by
    rw [List.length_append, hoff2]; rfl
  have hdec3 : decode [0x50] = some (.push 0, 1) := by rfl
  exact do_push h0 hb o (r := 0) (v := y) h2 hc3 hoff3 hdec3 (by decide)
    (by rw [hkeep 0 (by decide) (by decide)]; exact hr0) hyb
    (by have := h.deep; simp only [List.length_cons] at this; omega)

include h0 hb in
theorem run_const {s : State} {off k : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ constCode k ++ post) (hoff : pre.length = off)
    (hk : k < two64) (hd : 8 * (stk.length + 1) ≤ depth) :
    Inv addr depth s0 (run o 2 s) (off + 11) (k :: stk) := by
  let mov : List Nat := [0x48, 0xB8, k % 256, k / 256 % 256, k / 65536 % 256, k / 16777216 % 256,
    k / 4294967296 % 256, k / 1099511627776 % 256, k / 281474976710656 % 256,
    k / 72057594037927936 % 256]
  have hdec : decode mov = some (.movRI .s64 0 k, mov.length) := by
    have he : decode mov = some (.movRI .s64 0 (k % 256 + 256 * (k / 256 % 256 + 256 *
        (k / 65536 % 256 + 256 * (k / 16777216 % 256 + 256 * (k / 4294967296 % 256 + 256 *
        (k / 1099511627776 % 256 + 256 * (k / 281474976710656 % 256 + 256 *
        (k / 72057594037927936 % 256 + 256 * 0)))))))), 10) := by rfl
    rw [he]
    have hk' : k < 18446744073709551616 := hk
    have : k % 256 + 256 * (k / 256 % 256 + 256 * (k / 65536 % 256 + 256 * (k / 16777216 % 256 +
        256 * (k / 4294967296 % 256 + 256 * (k / 1099511627776 % 256 + 256 *
        (k / 281474976710656 % 256 + 256 * (k / 72057594037927936 % 256 + 256 * 0))))))) = k := by
      omega
    rw [this]; rfl
  have hc1 : code = pre ++ mov ++ ([0x50] ++ post) := by
    rw [hcode]; simp only [constCode, mov, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h1, hrax⟩ := do_movImm h0 hb o h hc1 hoff hdec (by show (10 : Nat) ≤ 15; omega) hk
  have hc2 : code = (pre ++ mov) ++ [0x50] ++ post := by
    rw [hc1]; simp only [List.append_assoc]
  have hoff2 : (pre ++ mov).length = off + 10 := by
    rw [List.length_append, hoff]; rfl
  have hdec2 : decode [0x50] = some (.push 0, 1) := by rfl
  have h2 := do_push h0 hb o (r := 0) (v := k) h1 hc2 hoff2 hdec2 (by decide) hrax hk hd
  exact h2

/-- The argument registers are not the ones the code writes. -/
theorem argReg_free (i : Nat) : argReg i ≠ 0 ∧ argReg i ≠ 4 ∧ argReg i ≠ 10 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 => show (9 : Nat) ≠ 0 ∧ (9 : Nat) ≠ 4 ∧ (9 : Nat) ≠ 10; decide

include h0 hb in
theorem run_param {s : State} {off i v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ paramCode i ++ post) (hoff : pre.length = off)
    (hi : i < 6) (hv : args[i]? = some v) (hvb : v < two64) (hd : 8 * (stk.length + 1) ≤ depth) :
    Inv addr depth s0 (run o 1 s) (off + (paramCode i).length) (v :: stk) := by
  have hil : i < args.length := by
    obtain ⟨h', _⟩ := List.getElem?_eq_some_iff.mp hv
    exact h'
  have hreg : s.reg (argReg i) = v := by
    obtain ⟨r0, r4, r10⟩ := argReg_free i
    rw [h.frame _ r0 r4 r10, h0.arg i hil]
    exact (List.getElem?_eq_some_iff.mp hv).2
  have hdec : decode (paramCode i) = some (.push (argReg i), (paramCode i).length) := by
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
  have hlen : (paramCode i).length ≤ 15 := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  exact do_push h0 hb o h hcode hoff hdec hlen hreg hvb hd

include h0 hb in
/-- The operands of `+` popped into rax and r10. -/
theorem run_operands {s : State} {off x y : Nat} {stk : List Nat}
    (h : Inv addr depth s0 s off (y :: x :: stk))
    {pre post : List Nat} (hcode : code = pre ++ [0x41, 0x5A, 0x58] ++ post) (hoff : pre.length = off) :
    Inv addr depth s0 (run o 2 s) (off + 3) stk ∧ (run o 2 s).reg 0 = x ∧ (run o 2 s).reg 10 = y := by
  have hc1 : code = pre ++ [0x41, 0x5A] ++ ([0x58] ++ post) := by
    rw [hcode]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hdec1 : decode [0x41, 0x5A] = some (.pop 10, 2) := by rfl
  obtain ⟨h1, hr10, _⟩ := do_pop h0 hb o (r := 10) h hc1 hoff hdec1 (by decide) (Or.inr rfl)
  have hc2 : code = (pre ++ [0x41, 0x5A]) ++ [0x58] ++ post := by
    rw [hc1]; simp only [List.append_assoc]
  have hoff2 : (pre ++ [0x41, 0x5A]).length = off + 2 := by
    rw [List.length_append, hoff]; rfl
  have hdec2 : decode [0x58] = some (.pop 0, 1) := by rfl
  obtain ⟨h2, hrax, hkeep⟩ := do_pop h0 hb o (r := 0) h1 hc2 hoff2 hdec2 (by decide) (Or.inl rfl)
  refine ⟨h2, hrax, ?_⟩
  show (step o (step o s)).reg 10 = y
  rw [hkeep 10 (by decide) (by decide)]; exact hr10

include h0 hb in
/-- `jnc +2; ud2; push rax` after an operation that left `r` in rax and `c` in the carry: the
    trap if `c`, else `r` pushed. -/
theorem run_checked {s : State} {off r : Nat} {c : Bool} {stk : List Nat}
    (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ [0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post)
    (hoff : pre.length = off) (hrax : s.reg 0 = r) (hr : r < two64) (hc : s.flags.cf = some c)
    (hd : 8 * (stk.length + 1) ≤ depth) :
    bif c then Traps code addr s0 (run o 2 s)
    else Inv addr depth s0 (run o 2 s) (off + 5) (r :: stk) := by
  have hc1 : code = pre ++ [0x73, 0x02, 0x0F, 0x0B] ++ ([0x50] ++ post) := by
    rw [hcode]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h1, hsame⟩ := do_jnc h0 hb o h hc1 hoff hc
  have hrax1 : (step o s).reg 0 = r := by rw [hsame]; exact hrax
  cases c
  · have hc2 : code = (pre ++ [0x73, 0x02, 0x0F, 0x0B]) ++ [0x50] ++ post := by
      rw [hc1]; simp only [List.append_assoc]
    have hoff2 : (pre ++ [0x73, 0x02, 0x0F, 0x0B]).length = off + 4 := by
      rw [List.length_append, hoff]; rfl
    have hdec : decode [0x50] = some (.push 0, 1) := by rfl
    exact do_push h0 hb o (r := 0) (v := r) h1 hc2 hoff2 hdec (by decide) hrax1 hr hd
  · have hc2 : code = (pre ++ [0x73, 0x02]) ++ [0x0F, 0x0B] ++ ([0x50] ++ post) := by
      rw [hc1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hoff2 : (pre ++ [0x73, 0x02]).length = off + 2 := by
      rw [List.length_append, hoff]; rfl
    exact do_ud2 h0 hb o h1 hc2 hoff2

include h0 hb in
/-- `pop r10; pop rax; sub rax, r10; jnc +2; ud2; push rax`: the difference, or the trap. -/
theorem run_minus (s : State) (x y : Nat) (stk pre post : List Nat)
    (hcode : code = pre ++ subCode ++ post) (h : Inv addr depth s0 s pre.length (y :: x :: stk))
    (hxb : x < two64) (hyb : y < two64) :
    match (bif Nat.ble y x then some (x - y) else none) with
    | some v => v < two64 ∧ Inv addr depth s0 (run o 5 s) (pre.length + subCode.length) (v :: stk)
    | none => Traps code addr s0 (run o 5 s) := by
  have hc1 : code = pre ++ [0x41, 0x5A, 0x58] ++
      ([0x4C, 0x29, 0xD0, 0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post) := by
    rw [hcode]; simp only [subCode, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h2, hrax, hr10⟩ := run_operands h0 hb o h hc1 rfl
  have hc3 : code = (pre ++ [0x41, 0x5A, 0x58]) ++ [0x4C, 0x29, 0xD0] ++
      ([0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post) := by
    rw [hc1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoff3 : (pre ++ [0x41, 0x5A, 0x58]).length = pre.length + 3 := by
    rw [List.length_append]; rfl
  obtain ⟨h3, hdiff, hcf⟩ := do_sub h0 hb o h2 hc3 hoff3 (by rfl) (by show (3 : Nat) ≤ 15; omega)
    hrax hr10 hxb hyb
  have hc4 : code = (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x29, 0xD0]) ++
      [0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post := by
    rw [hc3]; simp only [List.append_assoc]
  have hoff4 : (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x29, 0xD0]).length = pre.length + 6 := by
    rw [List.length_append, hoff3]; rfl
  have h5 := run_checked h0 hb o h3 hc4 hoff4 hdiff (Nat.mod_lt _ (by decide)) hcf
    (by have := h.deep; simp only [List.length_cons] at this; omega)
  cases hc : Nat.blt x y
  · have hle : y ≤ x := by
      rcases Nat.lt_or_ge x y with h' | h'
      · rw [Nat.blt_eq.mpr h'] at hc; cases hc
      · exact h'
    have hv : (x + two64 - y) % two64 = x - y := by
      rw [show x + two64 - y = x - y + two64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [Nat.ble_eq.mpr hle]
    rw [hc, hv] at h5
    exact ⟨by omega, h5⟩
  · have hlt : x < y := Nat.blt_eq.mp hc
    have hle : Nat.ble y x = false := by
      cases h' : Nat.ble y x
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h') (by omega)
    rw [hle]
    rw [hc] at h5
    exact h5

include h0 hb in
/-- `pop r10; pop rax; add rax, r10; jnc +2; ud2; push rax`: the sum, or the trap. -/
theorem run_plus (s : State) (x y : Nat) (stk pre post : List Nat)
    (hcode : code = pre ++ addCode ++ post) (h : Inv addr depth s0 s pre.length (y :: x :: stk))
    (hxb : x < two64) (hyb : y < two64) :
    match (bif Nat.blt (x + y) two64 then some (x + y) else none) with
    | some v => v < two64 ∧ Inv addr depth s0 (run o 5 s) (pre.length + addCode.length) (v :: stk)
    | none => Traps code addr s0 (run o 5 s) := by
  have hc1 : code = pre ++ [0x41, 0x5A, 0x58] ++
      ([0x4C, 0x01, 0xD0, 0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post) := by
    rw [hcode]; simp only [addCode, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h2, hrax, hr10⟩ := run_operands h0 hb o h hc1 rfl
  have hc3 : code = (pre ++ [0x41, 0x5A, 0x58]) ++ [0x4C, 0x01, 0xD0] ++
      ([0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post) := by
    rw [hc1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoff3 : (pre ++ [0x41, 0x5A, 0x58]).length = pre.length + 3 := by
    rw [List.length_append]; rfl
  obtain ⟨h3, hsum, hcf⟩ := do_add h0 hb o h2 hc3 hoff3 (by rfl) (by show (3 : Nat) ≤ 15; omega)
    hrax hr10 hxb hyb
  have hc4 : code = (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x01, 0xD0]) ++
      [0x73, 0x02, 0x0F, 0x0B, 0x50] ++ post := by
    rw [hc3]; simp only [List.append_assoc]
  have hoff4 : (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x01, 0xD0]).length = pre.length + 6 := by
    rw [List.length_append, hoff3]; rfl
  have h5 := run_checked h0 hb o h3 hc4 hoff4 hsum (Nat.mod_lt _ (by decide)) hcf
    (by have := h.deep; simp only [List.length_cons] at this; omega)
  cases hc : Nat.ble two64 (x + y)
  · have hlt : x + y < two64 := by
      rcases Nat.lt_or_ge (x + y) two64 with h' | h'
      · exact h'
      · rw [Nat.ble_eq.mpr h'] at hc; cases hc
    rw [Nat.blt_eq.mpr hlt]
    rw [hc, Nat.mod_eq_of_lt hlt] at h5
    exact ⟨hlt, h5⟩
  · have hge : two64 ≤ x + y := Nat.le_of_ble_eq_true hc
    have hlt : Nat.blt (x + y) two64 = false := by
      cases h' : Nat.blt (x + y) two64
      · rfl
      · exact absurd (Nat.blt_eq.mp h') (by omega)
    rw [hlt]
    rw [hc] at h5
    exact h5

include h0 hb in
/-- `pop r10; pop rax; add rax, r10; push rax`: the low 64 bits of the sum. -/
theorem run_wadd (s : State) (x y : Nat) (stk pre post : List Nat)
    (hcode : code = pre ++ waddCode ++ post) (h : Inv addr depth s0 s pre.length (y :: x :: stk))
    (hxb : x < two64) (hyb : y < two64) :
    match some ((x + y) % two64) with
    | some v => v < two64 ∧ Inv addr depth s0 (run o 4 s) (pre.length + waddCode.length) (v :: stk)
    | none => Traps code addr s0 (run o 4 s) := by
  have hc1 : code = pre ++ [0x41, 0x5A, 0x58] ++ ([0x4C, 0x01, 0xD0, 0x50] ++ post) := by
    rw [hcode]; simp only [waddCode, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h2, hrax, hr10⟩ := run_operands h0 hb o h hc1 rfl
  have hc3 : code = (pre ++ [0x41, 0x5A, 0x58]) ++ [0x4C, 0x01, 0xD0] ++ ([0x50] ++ post) := by
    rw [hc1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoff3 : (pre ++ [0x41, 0x5A, 0x58]).length = pre.length + 3 := by
    rw [List.length_append]; rfl
  obtain ⟨h3, hsum, _⟩ := do_add h0 hb o h2 hc3 hoff3 (by rfl) (by show (3 : Nat) ≤ 15; omega)
    hrax hr10 hxb hyb
  have hc4 : code = (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x01, 0xD0]) ++ [0x50] ++ post := by
    rw [hc3]; simp only [List.append_assoc]
  have hoff4 : (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x01, 0xD0]).length = pre.length + 6 := by
    rw [List.length_append, hoff3]; rfl
  have h4 := do_push h0 hb o (r := 0) (v := (x + y) % two64) h3 hc4 hoff4 (by rfl) (by decide)
    hsum (Nat.mod_lt _ (by decide)) (by have := h.deep; simp only [List.length_cons] at this; omega)
  exact ⟨Nat.mod_lt _ (by decide), h4⟩

include h0 hb in
/-- `pop r10; pop rax; cmp rax, r10; setcc al; movzx eax, al; push rax`: 1 if the comparison
    holds, else 0. -/
theorem run_cmp (op : Cmp) (s : State) (x y : Nat) (stk pre post : List Nat)
    (hcode : code = pre ++ setCode (setOp op.index) ++ post)
    (h : Inv addr depth s0 s pre.length (y :: x :: stk)) (hxb : x < two64) (hyb : y < two64) :
    match some (bif op.holds x y then 1 else 0) with
    | some v => v < two64 ∧ Inv addr depth s0 (run o 6 s)
        (pre.length + (setCode (setOp op.index)).length) (v :: stk)
    | none => Traps code addr s0 (run o 6 s) := by
  have hc1 : code = pre ++ [0x41, 0x5A, 0x58] ++
      ([0x4C, 0x39, 0xD0, 0x0F, setOp op.index, 0xC0, 0x0F, 0xB6, 0xC0, 0x50] ++ post) := by
    rw [hcode]; simp only [setCode, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h2, hrax, hr10⟩ := run_operands h0 hb o h hc1 rfl
  have hc3 : code = (pre ++ [0x41, 0x5A, 0x58]) ++ [0x4C, 0x39, 0xD0] ++
      ([0x0F, setOp op.index, 0xC0, 0x0F, 0xB6, 0xC0, 0x50] ++ post) := by
    rw [hc1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoff3 : (pre ++ [0x41, 0x5A, 0x58]).length = pre.length + 3 := by
    rw [List.length_append]; rfl
  obtain ⟨h3, hf⟩ := do_cmp h0 hb o h2 hc3 hoff3 (by rfl) (by show (3 : Nat) ≤ 15; omega) hrax hr10
  have hc4 : code = (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x39, 0xD0]) ++ [0x0F, setOp op.index, 0xC0]
      ++ ([0x0F, 0xB6, 0xC0, 0x50] ++ post) := by
    rw [hc3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoff4 : (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x39, 0xD0]).length = pre.length + 6 := by
    rw [List.length_append, hoff3]; rfl
  have hdec4 : decode [0x0F, setOp op.index, 0xC0] = some (.setcc (setOp op.index - 0x90) 0, 3) := by
    cases op <;> rfl
  obtain ⟨h4, hlow⟩ := do_setcc h0 hb o h3 hc4 hoff4 hdec4 (by show (3 : Nat) ≤ 15; omega)
    (by rw [hf]; exact test_setOp op x y hxb hyb)
  have hc5 : code = (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x39, 0xD0] ++ [0x0F, setOp op.index, 0xC0])
      ++ [0x0F, 0xB6, 0xC0] ++ ([0x50] ++ post) := by
    rw [hc4]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoff5 : (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x39, 0xD0] ++
      [0x0F, setOp op.index, 0xC0]).length = pre.length + 9 := by
    rw [List.length_append, hoff4]; rfl
  obtain ⟨h5, hax⟩ := do_movzx h0 hb o h4 hc5 hoff5 (by rfl) (by show (3 : Nat) ≤ 15; omega)
  have hc6 : code = (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x39, 0xD0] ++ [0x0F, setOp op.index, 0xC0]
      ++ [0x0F, 0xB6, 0xC0]) ++ [0x50] ++ post := by
    rw [hc5]; simp only [List.append_assoc]
  have hoff6 : (pre ++ [0x41, 0x5A, 0x58] ++ [0x4C, 0x39, 0xD0] ++ [0x0F, setOp op.index, 0xC0]
      ++ [0x0F, 0xB6, 0xC0]).length = pre.length + 12 := by
    rw [List.length_append, hoff5]; rfl
  have hvb : (bif op.holds x y then 1 else 0 : Nat) < two64 := by cases op.holds x y <;> decide
  have h6 := do_push h0 hb o (r := 0) (v := bif op.holds x y then 1 else 0) h5 hc6 hoff6
    (by rfl : decode [0x50] = some (.push 0, 1)) (by decide) (hax.trans hlow) hvb
    (by have := h.deep; simp only [List.length_cons] at this; omega)
  exact ⟨hvb, h6⟩

theorem split_code {code pre c post a ins b : List Nat} (h : code = pre ++ c ++ post)
    (hc : c = a ++ ins ++ b) : code = (pre ++ a) ++ ins ++ (b ++ post) := by
  rw [h]
  conv => lhs; rw [hc]
  simp only [List.append_assoc]

theorem size_le_code (s : List Bool) (e : Expr) : e.size ≤ (exprCode s e).length := by
  induction e generalizing s with
  | const k => simp [Expr.size, exprCode, guarded, guardCode]
  | param i => simp [Expr.size, exprCode, guarded, guardCode]
  | var i => simp [Expr.size, exprCode, guarded, guardCode]
  | add a b iha ihb =>
    have := iha s
    have := ihb (false :: s)
    simp [Expr.size, exprCode, guarded, guardCode]; omega
  | wadd a b iha ihb =>
    have := iha s
    have := ihb (false :: s)
    simp [Expr.size, exprCode, guarded, guardCode]; omega
  | sub a b iha ihb =>
    have := iha s
    have := ihb (false :: s)
    simp [Expr.size, exprCode, guarded, guardCode]; omega
  | cmp op a b iha ihb =>
    have := iha s
    have := ihb (false :: s)
    simp [Expr.size, exprCode, guarded, guardCode]; omega
  | letE e b ihe ihb =>
    have := ihe s
    have := ihb (true :: s)
    simp [Expr.size, exprCode, guarded, guardCode]; omega
  | ite c a b ihc iha ihb =>
    have := ihc s
    have := iha s
    have := ihb s
    simp [Expr.size, exprCode, ifCode, elseCode, fiCode]; omega
  | fold c i b ihc ihi ihb =>
    have := ihc s
    have := ihi (false :: s)
    have := ihb (false :: true :: true :: false :: s)
    simp [Expr.size, exprCode, enterCode, nextCode, closeCode, setupCode, guarded, guardCode]; omega
  | get i ih =>
    have := ih s
    simp [Expr.size, exprCode, getCode, checkCode, loadCode, guarded, guardCode]; omega

theorem iter_lt {f : Nat → Nat → Option Nat} {m : Nat}
    (hf : ∀ j a, j < m → a < two64 → ∀ r, f j a = some r → r < two64) :
    ∀ k i acc v, i + k ≤ m → acc < two64 → iter f k i acc = some v → v < two64 := by
  intro k
  induction k with
  | zero =>
    intro i acc v _ ha h
    injection h with h
    exact h ▸ ha
  | succ k ih =>
    intro i acc v hik ha h
    simp only [iter] at h
    split at h
    · rename_i r hr
      exact ih (i + 1) r v (by omega) (hf i acc (by omega) ha r hr) h
    · cases h

theorem eval_lt (args : List Nat) (xs : List UInt32) (hargs : ∀ a ∈ args, a < two64) (e : Expr)
    (hwf : e.wf args.length) :
    ∀ env : List Nat, (∀ a ∈ env, a < two64) → ∀ v, e.eval args xs env = some v → v < two64 := by
  induction e with
  | const k =>
    intro env _ v hv
    injection hv with hv
    exact hv ▸ hwf
  | param i =>
    intro env _ v hv
    exact hargs v (List.mem_of_getElem? hv)
  | var i =>
    intro env henv v hv
    exact henv v (List.mem_of_getElem? hv)
  | fold c i b ihc ihi ihb =>
    intro env henv v hv
    simp only [Expr.eval] at hv
    split at hv
    · rename_i k a hk ha
      have hkb := ihc hwf.1 env henv k hk
      refine iter_lt (m := k) (fun j x hj hx r hr => ihb hwf.2.2 (x :: j :: env) (fun y hy => ?_) r hr)
        k 0 a v (by omega) (ihi hwf.2.1 env henv a ha) hv
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact henv y hy
    · cases hv
  | letE e b ihe ihb =>
    intro env henv v hv
    simp only [Expr.eval] at hv
    split at hv
    · rename_i x hx
      refine ihb hwf.2 (x :: env) (fun a ha => ?_) v hv
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ihe hwf.1 env henv _ hx
      · exact henv a ha
    · cases hv
  | wadd a b _ _ =>
    intro env _ v hv
    simp only [Expr.eval] at hv
    split at hv
    · injection hv with hv; exact hv ▸ Nat.mod_lt _ (by decide)
    · cases hv
  | add a b _ _ =>
    intro env _ v hv
    simp only [Expr.eval] at hv
    split at hv
    · rename_i x y _ _
      cases hc : Nat.blt (x + y) two64
      · rw [hc] at hv; cases hv
      · rw [hc] at hv; injection hv with hv; exact hv ▸ Nat.blt_eq.mp hc
    · cases hv
  | sub a b iha _ =>
    intro env henv v hv
    simp only [Expr.eval] at hv
    split at hv
    · rename_i x y hx _
      cases hc : Nat.ble y x
      · rw [hc] at hv; cases hv
      · rw [hc] at hv; injection hv with hv
        have := iha hwf.1 env henv x hx
        omega
    · cases hv
  | cmp op a b _ _ =>
    intro env _ v hv
    simp only [Expr.eval] at hv
    split at hv
    · rename_i x y _ _
      injection hv with hv
      subst hv
      cases op.holds x y <;> decide
    · cases hv
  | ite c a b _ iha ihb =>
    intro env henv v hv
    simp only [Expr.eval] at hv
    split at hv
    · rename_i x _
      cases hz : Nat.beq x 0
      · rw [hz] at hv; exact iha hwf.2.1 env henv v hv
      · rw [hz] at hv; exact ihb hwf.2.2 env henv v hv
    · cases hv
  | get i ih =>
    intro env henv v hv
    simp only [Expr.eval] at hv
    split at hv
    · obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact Nat.lt_of_lt_of_le x.toNat_lt (show 2 ^ 32 ≤ two64 by decide)
    · cases hv

/-! ## Skipping -/

/-- The entry state with `d` in r11, the count of `if`s being skipped. -/
def withSkip (s0 : State) (d : Nat) : State := s0.setReg 11 d

theorem argReg_ne_11 (i : Nat) : argReg i ≠ 11 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 => show (9 : Nat) ≠ 11; decide

include h0 in
theorem atEntry_skip (d : Nat) : AtEntry code args addr depth (withSkip s0 d) := by
  have e4 : (withSkip s0 d).reg 4 = s0.reg 4 := reg_setReg_ne _ _ _ _ (by decide)
  refine
    { running := h0.running, rip := h0.rip, regs := ?_, codeByte := h0.codeByte,
      codeEnd := h0.codeEnd, arg := ?_, room := ?_, top := ?_, stack := ?_, slot := ?_ }
  · show (s0.setReg 11 d).regs.length = 16
    rw [regs_setReg, h0.regs]
  · intro i hi
    rw [show (withSkip s0 d).reg (argReg i) = s0.reg (argReg i) from
      reg_setReg_ne _ _ _ _ (argReg_ne_11 i)]
    exact h0.arg i hi
  · rw [e4]; exact h0.room
  · rw [e4]; exact h0.top
  · rw [e4]; exact h0.stack
  · rw [e4]; exact h0.slot

/-- Changing the skip count keeps the invariant. -/
theorem inv_skip {s0 s : State} {off off' d : Nat} {stk : List Nat} {f : Flags}
    (h : Inv addr depth s0 s off stk) (h16 : s0.regs.length = 16) :
    Inv addr depth (withSkip s0 d) { s.setReg 11 d with rip := addr + off', flags := f } off' stk := by
  have h4 : (4 : Nat) ≠ 11 := by decide
  have e4 : (withSkip s0 d).reg 4 = s0.reg 4 := reg_setReg_ne _ _ _ _ h4
  refine ⟨h.running, rfl, ?_, ?_, h.deep, ?_, h.perm, ?_, ?_, h.slot, h.trace⟩
  · show (s.setReg 11 d).regs.length = 16
    rw [regs_setReg, h.regs]
  · show (s.setReg 11 d).reg 4 + 8 * stk.length = (withSkip s0 d).reg 4
    rw [reg_setReg_ne _ _ _ _ h4, e4]; exact h.sp
  · intro r r0 r4 r10
    show (s.setReg 11 d).reg r = (s0.setReg 11 d).reg r
    by_cases hr : r = 11
    · subst hr
      rw [reg_setReg_self _ _ _ (by rw [h.regs]; omega), reg_setReg_self _ _ _ (by rw [h16]; omega)]
    · rw [reg_setReg_ne _ _ _ _ hr, reg_setReg_ne _ _ _ _ hr]; exact h.frame r r0 r4 r10
  · intro a ha
    rw [e4] at ha
    exact h.outside a ha
  · show Stack s.mem ((s.setReg 11 d).reg 4) stk
    rw [reg_setReg_ne _ _ _ _ h4]; exact h.stack

theorem withSkip_withSkip (s : State) (d d' : Nat) : withSkip (withSkip s d) d' = withSkip s d' := by
  unfold withSkip State.setReg
  simp only [List.set_set]

include h0 in
theorem skip_of {s : State} {off d : Nat} {stk : List Nat}
    (h : Inv addr depth (withSkip s0 d) s off stk) : s.reg 11 = d := by
  rw [h.frame 11 (by decide) (by decide) (by decide)]
  exact reg_setReg_self _ _ _ (by rw [h0.regs]; omega)

include h0 in
/-- Writing `v` to r11 moves the skip count to `v`. -/
theorem inv_skip_to {s : State} {off off' d d' : Nat} {stk : List Nat} {f : Flags}
    (h : Inv addr depth (withSkip s0 d) s off stk) :
    Inv addr depth (withSkip s0 d') { s.setReg 11 d' with rip := addr + off', flags := f }
      off' stk := by
  have := inv_skip (d := d') (off' := off') (f := f) h (atEntry_skip h0 d).regs
  rwa [withSkip_withSkip] at this

theorem test_self_zf (x : Nat) (hx : x < two64) :
    (logicF .s64 (Nat.land (x % Sz.s64.mod) (x % Sz.s64.mod))).2.zf = some (Nat.beq x 0) := by
  show some (Nat.beq (Nat.land (x % two64) (x % two64) % two64) 0) = _
  rw [Nat.mod_eq_of_lt hx, show Nat.land x x = x from Nat.and_self x, Nat.mod_eq_of_lt hx]

include h0 hb in
/-- `test r, r` sets ZF when `r` is 0. -/
theorem do_test {s : State} {off r x : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.aluRR .test_ .s64 r r, ins.length)) (hlen : ins.length ≤ 15)
    (hx : s.reg r = x) (hxb : x < two64) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).flags.zf = some (Nat.beq x 0) ∧
      ∀ r', (step o s).reg r' = s.reg r' := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have he : exec o (.aluRR .test_ .s64 r r) (addr + off + ins.length) s =
      { s with rip := addr + (off + ins.length),
               flags := (logicF .s64 (Nat.land (x % Sz.s64.mod) (x % Sz.s64.mod))).2 } := by
    show adv (addr + off + ins.length)
      { s with flags := (logicF .s64 (Nat.land (s.reg r % Sz.s64.mod) (s.reg r % Sz.s64.mod))).2 } = _
    rw [hx, Nat.add_assoc]; rfl
  rw [he]
  exact ⟨⟨h.running, rfl, h.regs, h.sp, h.deep, h.frame, h.perm, h.outside, h.stack, h.slot, h.trace⟩,
    test_self_zf x hxb, fun _ => rfl⟩

include h0 hb in
/-- A conditional jump forward by `rel`. -/
theorem do_jcc {s : State} {off cc rel : Nat} {c : Bool} {stk : List Nat}
    (h : Inv addr depth s0 s off stk) {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post)
    (hoff : pre.length = off) (hdec : decode ins = some (.jcc cc rel, ins.length))
    (hins : ins.length = 2) (hc : s.flags.test cc = some c) (hrel : off + 2 + rel ≤ code.length) :
    Inv addr depth s0 (step o s) (bif c then off + 2 + rel else off + 2) stk ∧
      (step o s).flags = s.flags ∧ ∀ r, (step o s).reg r = s.reg r := by
  rw [step_at h0 hb o h hcode hoff hdec (by omega), hins]
  have htgt : relTarget (addr + off + 2) rel = addr + (off + 2 + rel) := by
    show (rel + (addr + off + 2)) % two64 = addr + (off + 2 + rel)
    have := h0.codeEnd
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have he : exec o (.jcc cc rel) (addr + off + 2) s =
      { s with rip := addr + (bif c then off + 2 + rel else off + 2) } := by
    show (match s.flags.test cc with
      | some true => { s with rip := relTarget (addr + off + 2) rel }
      | some false => adv (addr + off + 2) s
      | none => halt .stuck s) = _
    rw [hc]
    cases c
    · show { s with rip := addr + off + 2 } = { s with rip := addr + (off + 2) }
      rw [Nat.add_assoc]
    · show { s with rip := relTarget (addr + off + 2) rel } =
        { s with rip := addr + (off + 2 + rel) }
      rw [htgt]
  rw [he]
  exact ⟨inv_rip h, rfl, fun _ => rfl⟩

include h0 hb in
/-- `jmp` forward by `rel`. -/
theorem do_jmp {s : State} {off rel : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.jmp rel, ins.length)) (hins : ins.length = 5)
    (hrel : off + 5 + rel ≤ code.length) :
    Inv addr depth s0 (step o s) (off + 5 + rel) stk := by
  rw [step_at h0 hb o h hcode hoff hdec (by omega), hins]
  have htgt : relTarget (addr + off + 5) rel = addr + (off + 5 + rel) := by
    show (rel + (addr + off + 5)) % two64 = addr + (off + 5 + rel)
    have := h0.codeEnd
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have he : exec o (.jmp rel) (addr + off + 5) s = { s with rip := addr + (off + 5 + rel) } := by
    show { s with rip := relTarget (addr + off + 5) rel } = _
    rw [htgt]
  rw [he]
  exact inv_rip h

include h0 hb in
theorem do_addSkip {s : State} {off d : Nat} {stk : List Nat}
    (h : Inv addr depth (withSkip s0 d) s off stk) {pre post : List Nat}
    (hcode : code = pre ++ [0x49, 0x83, 0xC3, 0x01] ++ post) (hoff : pre.length = off)
    (hd : d + 1 < two64) : Inv addr depth (withSkip s0 (d + 1)) (step o s) (off + 4) stk := by
  have hr := skip_of h0 h
  have hdec : decode [0x49, 0x83, 0xC3, 0x01] = some (.aluRI .add .s64 11 1, 4) := by rfl
  rw [step_at (atEntry_skip h0 d) hb o h hcode hoff hdec (by decide)]
  show Inv addr depth (withSkip s0 (d + 1)) (exec o (.aluRI .add .s64 11 1) (addr + off + 4) s)
    (off + 4) stk
  have hv : (addF .s64 d 1).1 % two64 = d + 1 := by
    show (d % two64 + 1 % two64) % two64 % two64 = d + 1
    rw [Nat.mod_eq_of_lt (show d < two64 by omega), Nat.mod_eq_of_lt (show (1 : Nat) < two64 by decide),
      Nat.mod_mod, Nat.mod_eq_of_lt hd]
  have he : exec o (.aluRI .add .s64 11 1) (addr + off + 4) s =
      { s.setReg 11 (d + 1) with rip := addr + (off + 4), flags := (addF .s64 d 1).2 } := by
    show adv (addr + off + 4)
      { s.setReg 11 ((addF .s64 (s.reg 11) 1).1 % two64) with flags := (addF .s64 (s.reg 11) 1).2 } = _
    rw [hr, hv, Nat.add_assoc]; rfl
  rw [he]
  exact inv_skip_to h0 h

include h0 hb in
theorem do_subSkip {s : State} {off d : Nat} {stk : List Nat}
    (h : Inv addr depth (withSkip s0 d) s off stk) {pre post : List Nat}
    (hcode : code = pre ++ [0x49, 0x83, 0xEB, 0x01] ++ post) (hoff : pre.length = off)
    (hd : d < two64) (h1 : 0 < d) : Inv addr depth (withSkip s0 (d - 1)) (step o s) (off + 4) stk := by
  have hr := skip_of h0 h
  have hdec : decode [0x49, 0x83, 0xEB, 0x01] = some (.aluRI .sub .s64 11 1, 4) := by rfl
  rw [step_at (atEntry_skip h0 d) hb o h hcode hoff hdec (by decide)]
  show Inv addr depth (withSkip s0 (d - 1)) (exec o (.aluRI .sub .s64 11 1) (addr + off + 4) s)
    (off + 4) stk
  have hv : (subF .s64 d 1).1 % two64 = d - 1 := by
    show (d % two64 + two64 - 1 % two64) % two64 % two64 = d - 1
    rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (show (1 : Nat) < two64 by decide), Nat.mod_mod,
      show d + two64 - 1 = d - 1 + two64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have he : exec o (.aluRI .sub .s64 11 1) (addr + off + 4) s =
      { s.setReg 11 (d - 1) with rip := addr + (off + 4), flags := (subF .s64 d 1).2 } := by
    show adv (addr + off + 4)
      { s.setReg 11 ((subF .s64 (s.reg 11) 1).1 % two64) with flags := (subF .s64 (s.reg 11) 1).2 } = _
    rw [hr, hv, Nat.add_assoc]; rfl
  rw [he]
  exact inv_skip_to h0 h

include h0 hb in
theorem do_cmpSkip {s : State} {off d : Nat} {stk : List Nat}
    (h : Inv addr depth (withSkip s0 d) s off stk) {pre post : List Nat}
    (hcode : code = pre ++ [0x49, 0x83, 0xFB, 0x01] ++ post) (hoff : pre.length = off)
    (hd : d < two64) :
    Inv addr depth (withSkip s0 d) (step o s) (off + 4) stk ∧
      (step o s).flags.test 7 = some (!(Nat.blt d 1 || Nat.beq d 1)) ∧
      (step o s).flags.test 4 = some (Nat.beq d 1) := by
  have hr := skip_of h0 h
  have hdec : decode [0x49, 0x83, 0xFB, 0x01] = some (.aluRI .cmp .s64 11 1, 4) := by rfl
  rw [step_at (atEntry_skip h0 d) hb o h hcode hoff hdec (by decide)]
  have hm : d % two64 = d := Nat.mod_eq_of_lt hd
  have hcf : (subF .s64 d 1).2.cf = some (Nat.blt d 1) := by
    show some (Nat.blt (d % two64) (1 % two64)) = _
    rw [hm, Nat.mod_eq_of_lt (show (1 : Nat) < two64 by decide)]
  have hzf : (subF .s64 d 1).2.zf = some (Nat.beq d 1) := by
    show some (Nat.beq ((d % two64 + two64 - 1 % two64) % two64) 0) = _
    rw [hm, Nat.mod_eq_of_lt (show (1 : Nat) < two64 by decide),
      beq_diff_zero d 1 hd (by decide)]
  have he : exec o (.aluRI .cmp .s64 11 1) (addr + off + 4) s =
      { s with rip := addr + (off + 4), flags := (subF .s64 d 1).2 } := by
    show adv (addr + off + 4) { s with flags := (subF .s64 (s.reg 11) 1).2 } = _
    rw [hr, Nat.add_assoc]; rfl
  show Inv addr depth (withSkip s0 d) (exec o (.aluRI .cmp .s64 11 1) (addr + off + 4) s) (off + 4) stk ∧
    (exec o (.aluRI .cmp .s64 11 1) (addr + off + 4) s).flags.test 7 = _ ∧
    (exec o (.aluRI .cmp .s64 11 1) (addr + off + 4) s).flags.test 4 = _
  rw [he]
  refine ⟨⟨h.running, rfl, h.regs, h.sp, h.deep, h.frame, h.perm, h.outside, h.stack, h.slot, h.trace⟩,
    ?_, hzf⟩
  show (match opt2 (fun c z => c || z) (subF .s64 d 1).2.cf (subF .s64 d 1).2.zf with
    | some v => some (!v)
    | none => none) = _
  rw [hcf, hzf]; rfl

include h0 hb in
theorem do_movSkip {s : State} {off d : Nat} {stk : List Nat}
    (h : Inv addr depth (withSkip s0 d) s off stk) {pre post : List Nat}
    (hcode : code = pre ++ [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00] ++ post) (hoff : pre.length = off) :
    Inv addr depth (withSkip s0 1) (step o s) (off + 6) stk := by
  have hdec : decode [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00] = some (.movRI .s32 11 1, 6) := by rfl
  rw [step_at (atEntry_skip h0 d) hb o h hcode hoff hdec (by decide)]
  have he : exec o (.movRI .s32 11 1) (addr + off + 6) s =
      { s.setReg 11 1 with rip := addr + (off + 6), flags := s.flags } := by
    show adv (addr + off + 6) (s.setReg 11 (1 % two32)) = _
    rw [Nat.add_assoc]; rfl
  show Inv addr depth (withSkip s0 1) (exec o (.movRI .s32 11 1) (addr + off + 6) s) (off + 6) stk
  rw [he]
  exact inv_skip_to h0 h

include h0 hb in
theorem do_xorSkip {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ [0x45, 0x31, 0xDB] ++ post) (hoff : pre.length = off) :
    Inv addr depth (withSkip s0 0) (step o s) (off + 3) stk := by
  have hdec : decode [0x45, 0x31, 0xDB] = some (.aluRR .xor .s32 11 11, 3) := by rfl
  rw [step_at h0 hb o h hcode hoff hdec (by decide)]
  have hv : (logicF .s32 (Nat.xor (s.reg 11 % Sz.s32.mod) (s.reg 11 % Sz.s32.mod))).1 % two32 = 0 := by
    rw [show Nat.xor (s.reg 11 % Sz.s32.mod) (s.reg 11 % Sz.s32.mod) = 0 from Nat.xor_self _]
    rfl
  have he : exec o (.aluRR .xor .s32 11 11) (addr + off + 3) s =
      { s.setReg 11 0 with rip := addr + (off + 3),
                           flags := (logicF .s32 (Nat.xor (s.reg 11 % Sz.s32.mod) (s.reg 11 % Sz.s32.mod))).2 } := by
    show adv (addr + off + 3)
      { s.setReg 11 ((logicF .s32 (Nat.xor (s.reg 11 % Sz.s32.mod) (s.reg 11 % Sz.s32.mod))).1 % two32) with
        flags := (logicF .s32 (Nat.xor (s.reg 11 % Sz.s32.mod) (s.reg 11 % Sz.s32.mod))).2 } = _
    rw [hv, Nat.add_assoc]; rfl
  show Inv addr depth (withSkip s0 0) (exec o (.aluRR .xor .s32 11 11) (addr + off + 3) s) (off + 3) stk
  rw [he]
  exact inv_skip h h0.regs

/-! ## The instructions of a loop -/

include h0 hb in
/-- `mov r, [rsp + 8k]`: the value `k` down the stack. -/
theorem do_loadSp {s : State} {off k r v : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.load .s64 r 4 (8 * k), ins.length)) (hlen : ins.length ≤ 15)
    (hr : r = 0 ∨ r = 10) (hk : stk[k]? = some v) (hv : v < two64) :
    Inv addr depth s0 (step o s) (off + ins.length) stk ∧ (step o s).reg r = v ∧
      ∀ r', r' ≠ r → (step o s).reg r' = s.reg r' := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  have hkl : k < stk.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsp := h.sp
  have htop := h0.top
  have hroom := h0.room
  have hdeep := h.deep
  have hrd : ∀ x, s.reg 4 + 8 * k ≤ x → x < s.reg 4 + 8 * k + 8 →
      (s.mem.perm x).readable = true := by
    intro x h1 h2
    rw [h.perm, h0.stack x (by omega) (by omega)]; rfl
  have hc : checkAccess s.mem Perm.readable (s.reg 4 + 8 * k) 8 = none :=
    checkAccess_none _ _ _ _ (by omega) hrd
  have hm : (8 * k + s.reg 4) % two64 = s.reg 4 + 8 * k := by
    rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
  have he : exec o (.load .s64 r 4 (8 * k)) (addr + off + ins.length) s =
      { s.setReg r v with rip := addr + (off + ins.length), flags := s.flags } := by
    show loadOp .s64 r ((8 * k + s.reg 4) % two64) (addr + off + ins.length) s = _
    rw [hm]
    unfold loadOp
    simp only [show Sz.s64.bytes = 8 from rfl, hc, Stack.get h.stack hk]
    show adv (addr + off + ins.length) (s.setReg r (v % two64)) = _
    rw [Nat.mod_eq_of_lt hv, Nat.add_assoc]
    rfl
  rw [he]
  refine ⟨inv_set h hr, ?_, fun r' hr' => ?_⟩
  · show (s.setReg r v).reg r = v
    exact reg_setReg_self _ _ _ (by rcases hr with rfl | rfl <;> (rw [h.regs]; omega))
  · show (s.setReg r v).reg r' = s.reg r'
    exact reg_setReg_ne _ _ _ _ hr'

theorem pushVal_reg (v rip' r : Nat) (s : State) (h : r ≠ 4) : (pushVal v rip' s).reg r = s.reg r := by
  unfold pushVal
  simp only
  split
  · rfl
  · exact reg_setReg_ne _ _ _ _ h

include h0 hb in
/-- A push keeps every register but rsp. -/
theorem push_reg {s : State} {off r r' : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.push r, ins.length)) (hlen : ins.length ≤ 15) (h4 : r' ≠ 4) :
    (step o s).reg r' = s.reg r' := by
  rw [step_at h0 hb o h hcode hoff hdec hlen]
  exact pushVal_reg _ _ _ _ h4

include h0 hb in
/-- `add r10, 1`. -/
theorem do_inc {s : State} {off x : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ [0x49, 0x83, 0xC2, 0x01] ++ post)
    (hoff : pre.length = off) (hx : s.reg 10 = x) (hxb : x + 1 < two64) :
    Inv addr depth s0 (step o s) (off + 4) stk ∧ (step o s).reg 10 = x + 1 ∧
      (step o s).reg 0 = s.reg 0 := by
  have hdec : decode [0x49, 0x83, 0xC2, 0x01] = some (.aluRI .add .s64 10 1, 4) := by rfl
  rw [step_at h0 hb o h hcode hoff hdec (by decide)]
  have hv : (addF .s64 x 1).1 % two64 = x + 1 := by
    show (x % two64 + 1 % two64) % two64 % two64 = x + 1
    rw [Nat.mod_eq_of_lt (show x < two64 by omega), Nat.mod_eq_of_lt (show (1 : Nat) < two64 by decide),
      Nat.mod_mod, Nat.mod_eq_of_lt hxb]
  have he : exec o (.aluRI .add .s64 10 1) (addr + off + 4) s =
      { s.setReg 10 (x + 1) with rip := addr + (off + 4), flags := (addF .s64 x 1).2 } := by
    show adv (addr + off + 4)
      { s.setReg 10 ((addF .s64 (s.reg 10) 1).1 % two64) with flags := (addF .s64 (s.reg 10) 1).2 } = _
    rw [hx, hv, Nat.add_assoc]; rfl
  rw [show ([0x49, 0x83, 0xC2, 0x01] : List Nat).length = 4 from rfl, he]
  refine ⟨inv_set h (Or.inr rfl), ?_, ?_⟩
  · show (s.setReg 10 (x + 1)).reg 10 = x + 1
    exact reg_setReg_self _ _ _ (by rw [h.regs]; omega)
  · show (s.setReg 10 (x + 1)).reg 0 = s.reg 0
    exact reg_setReg_ne _ _ _ _ (by decide)

include h0 hb in
/-- `xor eax, eax`. -/
theorem do_zero {s : State} {off : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre post : List Nat} (hcode : code = pre ++ [0x31, 0xC0] ++ post) (hoff : pre.length = off) :
    Inv addr depth s0 (step o s) (off + 2) stk ∧ (step o s).reg 0 = 0 ∧
      (step o s).reg 10 = s.reg 10 := by
  have hdec : decode [0x31, 0xC0] = some (.aluRR .xor .s32 0 0, 2) := by rfl
  rw [step_at h0 hb o h hcode hoff hdec (by decide)]
  have hv : (logicF .s32 (Nat.xor (s.reg 0 % Sz.s32.mod) (s.reg 0 % Sz.s32.mod))).1 % two32 = 0 := by
    rw [show Nat.xor (s.reg 0 % Sz.s32.mod) (s.reg 0 % Sz.s32.mod) = 0 from Nat.xor_self _]
    rfl
  have he : exec o (.aluRR .xor .s32 0 0) (addr + off + 2) s =
      { s.setReg 0 0 with rip := addr + (off + 2),
                          flags := (logicF .s32 (Nat.xor (s.reg 0 % Sz.s32.mod) (s.reg 0 % Sz.s32.mod))).2 } := by
    show adv (addr + off + 2)
      { s.setReg 0 ((logicF .s32 (Nat.xor (s.reg 0 % Sz.s32.mod) (s.reg 0 % Sz.s32.mod))).1 % two32) with
        flags := (logicF .s32 (Nat.xor (s.reg 0 % Sz.s32.mod) (s.reg 0 % Sz.s32.mod))).2 } = _
    rw [hv, Nat.add_assoc]; rfl
  rw [show ([0x31, 0xC0] : List Nat).length = 2 from rfl, he]
  refine ⟨inv_set h (Or.inl rfl), ?_, ?_⟩
  · show (s.setReg 0 0).reg 0 = 0
    exact reg_setReg_self _ _ _ (by rw [h.regs]; omega)
  · show (s.setReg 0 0).reg 10 = s.reg 10
    exact reg_setReg_ne _ _ _ _ (by decide)

include h0 hb in
/-- `call` forward by `rel`: the return address is pushed. -/
theorem do_call {s : State} {off rel : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.call rel, ins.length)) (hins : ins.length = 5)
    (hrel : off + 5 + rel ≤ code.length) (hd : 8 * (stk.length + 1) ≤ depth) :
    Inv addr depth s0 (step o s) (off + 5 + rel) ((addr + off + 5) :: stk) := by
  rw [step_at h0 hb o h hcode hoff hdec (by omega), hins]
  have htgt : relTarget (addr + off + 5) rel = addr + (off + 5 + rel) := by
    show (rel + (addr + off + 5)) % two64 = addr + (off + 5 + rel)
    have := h0.codeEnd
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hlt : addr + off + 5 < two64 := by
    have := h0.codeEnd
    omega
  show Inv addr depth s0 (pushVal (addr + off + 5) (relTarget (addr + off + 5) rel) s) _ _
  rw [htgt]
  exact inv_push h0 h hlt hd

include h0 hb in
/-- `ret` to an address pushed below the caller's: a jump. -/
theorem do_retTo {s : State} {off off' : Nat} {stk : List Nat}
    (h : Inv addr depth s0 s off ((addr + off') :: stk))
    {pre post : List Nat} (hcode : code = pre ++ [0xC3] ++ post) (hoff : pre.length = off) :
    Inv addr depth s0 (step o s) off' stk ∧ (step o s).reg 0 = s.reg 0 := by
  have hdec : decode [0xC3] = some (.ret, 1) := by rfl
  rw [step_at h0 hb o h hcode hoff hdec (by decide)]
  have hsp : s.reg 4 + 8 * (stk.length + 1) = s0.reg 4 := h.sp
  have htop := h0.top
  have hroom := h0.room
  have hdeep : 8 * (stk.length + 1) ≤ depth := h.deep
  have hrd : ∀ x, s.reg 4 ≤ x → x < s.reg 4 + 8 → (s.mem.perm x).readable = true := by
    intro x h1 h2
    rw [h.perm, h0.stack x (by omega) (by omega)]; rfl
  have hc : checkAccess s.mem Perm.readable (s.reg 4) 8 = none :=
    checkAccess_none _ _ _ _ (by omega) hrd
  have hload : loadLE s.mem (s.reg 4) 8 = addr + off' := h.stack.1
  have hslot : Nat.ble s.retSlot (s.reg 4) = false := by
    rw [h.slot, h0.slot]; exact ble_false (by omega)
  have he : exec o .ret (addr + off + ([0xC3] : List Nat).length) s =
      { s.setReg 4 (s.reg 4 + 8) with rip := addr + off' } := by
    show ret s = _
    unfold ret
    simp only [hc, hload]
    show (bif Nat.ble s.retSlot (s.reg 4) then _ else _) = _
    rw [hslot, Nat.mod_eq_of_lt (show s.reg 4 + 8 < two64 by omega)]
    rfl
  rw [he]
  have h4 : (4 : Nat) < s.regs.length := by rw [h.regs]; omega
  refine ⟨⟨h.running, rfl, ?_, ?_, by omega, ?_, h.perm, h.outside, ?_, h.slot, h.trace⟩, ?_⟩
  · show (s.setReg 4 (s.reg 4 + 8)).regs.length = 16
    rw [regs_setReg, h.regs]
  · show (s.setReg 4 (s.reg 4 + 8)).reg 4 + 8 * stk.length = s0.reg 4
    rw [reg_setReg_self _ _ _ h4]; omega
  · intro r r0 r4 r10
    show (s.setReg 4 (s.reg 4 + 8)).reg r = s0.reg r
    rw [reg_setReg_ne _ _ _ _ r4]; exact h.frame r r0 r4 r10
  · show Stack s.mem ((s.setReg 4 (s.reg 4 + 8)).reg 4) stk
    rw [reg_setReg_self _ _ _ h4]; exact h.stack.2
  · show (s.setReg 4 (s.reg 4 + 8)).reg 0 = s.reg 0
    exact reg_setReg_ne _ _ _ _ (by decide)

include h0 hb in
/-- `jmp` backward to offset `off'`. -/
theorem do_jmpBack {s : State} {off off' rel : Nat} {stk : List Nat} (h : Inv addr depth s0 s off stk)
    {pre ins post : List Nat} (hcode : code = pre ++ ins ++ post) (hoff : pre.length = off)
    (hdec : decode ins = some (.jmp rel, ins.length)) (hins : ins.length = 5)
    (hrel : rel + (off + 5) = two64 + off') (hoff' : off' ≤ code.length) :
    Inv addr depth s0 (step o s) off' stk := by
  rw [step_at h0 hb o h hcode hoff hdec (by omega), hins]
  have htgt : relTarget (addr + off + 5) rel = addr + off' := by
    show (rel + (addr + off + 5)) % two64 = addr + off'
    have := h0.codeEnd
    rw [show rel + (addr + off + 5) = two64 + (addr + off') by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  have he : exec o (.jmp rel) (addr + off + 5) s = { s with rip := addr + off' } := by
    show { s with rip := relTarget (addr + off + 5) rel } = _
    rw [htgt]
  rw [he]
  exact inv_rip h

/-- The code `c` computes `res`: run on a stack with room for `size` words, it pushes the value,
    or traps. -/
def Runs (code : List Nat) (addr depth : Nat) (s0 : State) (o : Oracle) (c : List Nat)
    (size : Nat) (P : List Nat → Prop) (res : Option Nat) : Prop :=
  ∀ (pre post : List Nat), code = pre ++ c ++ post → ∀ (s : State) (stk : List Nat), P stk →
    Inv addr depth s0 s pre.length stk → 8 * (stk.length + size) ≤ depth →
    match res with
    | some v => v < two64 ∧ ∃ k, Inv addr depth s0 (run o k s) (pre.length + c.length) (v :: stk)
    | none => ∃ k, Traps code addr s0 (run o k s)

/-- A binary node: the left operand, the right operand, then the operator's code, which pops
    both and pushes `f x y` or traps. -/
theorem run_bin {ca cb opc : List Nat} {sa sb n : Nat} {ra rb : Option Nat}
    {P Q : List Nat → Prop} (f : Nat → Nat → Option Nat) (hra : Runs code addr depth s0 o ca sa P ra)
    (hrb : Runs code addr depth s0 o cb sb Q rb) (hPQ : ∀ x stk, P stk → Q (x :: stk))
    (hop : ∀ (s : State) (x y : Nat) (stk pre post : List Nat), code = pre ++ opc ++ post →
      Inv addr depth s0 s pre.length (y :: x :: stk) → x < two64 → y < two64 →
      match f x y with
      | some v => v < two64 ∧ Inv addr depth s0 (run o n s) (pre.length + opc.length) (v :: stk)
      | none => Traps code addr s0 (run o n s)) :
    Runs code addr depth s0 o (ca ++ cb ++ opc) (sa + sb + 1) P
      (match (generalizing := false) ra, rb with
        | some x, some y => f x y
        | _, _ => none) := by
  intro pre post hcode s stk hP h hd
  have hca : code = pre ++ ca ++ (cb ++ opc ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have ha := hra pre _ hca s stk hP h (by omega)
  cases ra with
  | none => exact ha
  | some x =>
    obtain ⟨hx, ka, ha⟩ := ha
    have hcb : code = (pre ++ ca) ++ cb ++ (opc ++ post) := by
      rw [hca]; simp only [List.append_assoc]
    have hoa : (pre ++ ca).length = pre.length + ca.length := List.length_append
    have hbx := hrb (pre ++ ca) _ hcb (run o ka s) (x :: stk) (hPQ x stk hP) (hoa ▸ ha)
      (by simp only [List.length_cons]; omega)
    cases rb with
    | none =>
      obtain ⟨kb, hb'⟩ := hbx
      exact ⟨ka + kb, by rw [run_add]; exact hb'⟩
    | some y =>
      obtain ⟨hy, kb, hb'⟩ := hbx
      have hco : code = (pre ++ ca ++ cb) ++ opc ++ post := by
        rw [hcb]; simp only [List.append_assoc]
      have hoo : (pre ++ ca ++ cb).length = (pre ++ ca).length + cb.length := List.length_append
      have hbin := hop _ x y stk (pre ++ ca ++ cb) post hco (hoo ▸ hb') hx hy
      have hlen : pre.length + (ca ++ cb ++ opc).length =
          (pre ++ ca ++ cb).length + opc.length := by
        simp only [List.length_append]; omega
      show match f x y with
        | some v => v < two64 ∧ ∃ k, Inv addr depth s0 (run o k s)
            (pre.length + (ca ++ cb ++ opc).length) (v :: stk)
        | none => ∃ k, Traps code addr s0 (run o k s)
      revert hbin
      cases f x y with
      | none => intro hbin; exact ⟨ka + kb + n, by rw [run_add, run_add]; exact hbin⟩
      | some v =>
        intro ⟨hv, hbin⟩
        exact ⟨hv, ka + kb + n, by rw [run_add, run_add, hlen]; exact hbin⟩

/-- A `let`: the bound expression, the body run with its value on the stack, then code that drops
    the value from under the result. -/
theorem run_let {ce cb opc : List Nat} {se sb n : Nat} {re : Option Nat} {rb : Nat → Option Nat}
    {P : List Nat → Prop} {Q : Nat → List Nat → Prop}
    (hre : Runs code addr depth s0 o ce se P re)
    (hrb : ∀ x, re = some x → Runs code addr depth s0 o cb sb (Q x) (rb x))
    (hPQ : ∀ x stk, P stk → Q x (x :: stk))
    (hop : ∀ (s : State) (x y : Nat) (stk pre post : List Nat), code = pre ++ opc ++ post →
      Inv addr depth s0 s pre.length (y :: x :: stk) → x < two64 → y < two64 →
      y < two64 ∧ Inv addr depth s0 (run o n s) (pre.length + opc.length) (y :: stk)) :
    Runs code addr depth s0 o (ce ++ cb ++ opc) (se + sb + 1) P
      (match (generalizing := false) re with
        | some x => rb x
        | none => none) := by
  intro pre post hcode s stk hP h hd
  have hce : code = pre ++ ce ++ (cb ++ opc ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have he := hre pre _ hce s stk hP h (by omega)
  cases re with
  | none => exact he
  | some x =>
    obtain ⟨hx, ke, he⟩ := he
    have hcb : code = (pre ++ ce) ++ cb ++ (opc ++ post) := by
      rw [hce]; simp only [List.append_assoc]
    have hoe : (pre ++ ce).length = pre.length + ce.length := List.length_append
    have hbx := hrb x rfl (pre ++ ce) _ hcb (run o ke s) (x :: stk) (hPQ x stk hP) (hoe ▸ he)
      (by simp only [List.length_cons]; omega)
    show match rb x with
      | some v => v < two64 ∧ ∃ k, Inv addr depth s0 (run o k s)
          (pre.length + (ce ++ cb ++ opc).length) (v :: stk)
      | none => ∃ k, Traps code addr s0 (run o k s)
    revert hbx
    cases rb x with
    | none => intro ⟨kb, hb'⟩; exact ⟨ke + kb, by rw [run_add]; exact hb'⟩
    | some y =>
      intro ⟨hy, kb, hb'⟩
      have hco : code = (pre ++ ce ++ cb) ++ opc ++ post := by
        rw [hcb]; simp only [List.append_assoc]
      have hoo : (pre ++ ce ++ cb).length = (pre ++ ce).length + cb.length := List.length_append
      have hbin := hop _ x y stk (pre ++ ce ++ cb) post hco (hoo ▸ hb') hx hy
      have hlen : pre.length + (ce ++ cb ++ opc).length =
          (pre ++ ce ++ cb).length + opc.length := by
        simp only [List.length_append]; omega
      exact ⟨hy, ke + kb + n, by rw [run_add, run_add, hlen]; exact hbin.2⟩

/-- `c` takes the skip count from `d` to `d'` and the stack from `stk` to `stk'`. -/
def Goes (code : List Nat) (addr depth : Nat) (s0 : State) (o : Oracle) (c : List Nat)
    (d : Nat) (stk : List Nat) (d' : Nat) (stk' : List Nat) : Prop :=
  ∀ (pre post : List Nat), code = pre ++ c ++ post → ∀ (s : State),
    Inv addr depth (withSkip s0 d) s pre.length stk →
    ∃ k, Inv addr depth (withSkip s0 d') (run o k s) (pre.length + c.length) stk'

def Faults (code : List Nat) (addr depth : Nat) (s0 : State) (o : Oracle) (c : List Nat)
    (d : Nat) (stk : List Nat) : Prop :=
  ∀ (pre post : List Nat), code = pre ++ c ++ post → ∀ (s : State),
    Inv addr depth (withSkip s0 d) s pre.length stk → ∃ k, Traps code addr s0 (run o k s)

theorem Goes.append {o : Oracle} {c1 c2 stk stk' stk'' : List Nat} {d d' d'' : Nat}
    (h1 : Goes code addr depth s0 o c1 d stk d' stk')
    (h2 : Goes code addr depth s0 o c2 d' stk' d'' stk'') :
    Goes code addr depth s0 o (c1 ++ c2) d stk d'' stk'' := by
  intro pre post hcode s h
  obtain ⟨k1, g1⟩ := h1 pre (c2 ++ post) (by rw [hcode]; simp only [List.append_assoc]) s h
  obtain ⟨k2, g2⟩ := h2 (pre ++ c1) post (by rw [hcode]; simp only [List.append_assoc]) _
    (by rw [List.length_append]; exact g1)
  refine ⟨k1 + k2, ?_⟩
  rw [List.length_append] at g2
  rw [run_add, List.length_append, ← Nat.add_assoc]
  exact g2

theorem Faults.append {o : Oracle} {c1 stk : List Nat} {d : Nat}
    (h : Faults code addr depth s0 o c1 d stk) (c2 : List Nat) :
    Faults code addr depth s0 o (c1 ++ c2) d stk :=
  fun pre post hcode s hi => h pre (c2 ++ post) (by rw [hcode]; simp only [List.append_assoc]) s hi

theorem Goes.faults {o : Oracle} {c1 c2 stk stk' : List Nat} {d d' : Nat}
    (h1 : Goes code addr depth s0 o c1 d stk d' stk') (h2 : Faults code addr depth s0 o c2 d' stk') :
    Faults code addr depth s0 o (c1 ++ c2) d stk := by
  intro pre post hcode s h
  obtain ⟨k1, g1⟩ := h1 pre (c2 ++ post) (by rw [hcode]; simp only [List.append_assoc]) s h
  obtain ⟨k2, g2⟩ := h2 (pre ++ c1) post (by rw [hcode]; simp only [List.append_assoc]) _
    (by rw [List.length_append]; exact g1)
  exact ⟨k1 + k2, by rw [run_add]; exact g2⟩

theorem Runs.goes {o : Oracle} {c stk : List Nat} {size v : Nat} {P : List Nat → Prop}
    (h : Runs code addr depth (withSkip s0 0) o c size P (some v)) (hP : P stk)
    (hd : 8 * (stk.length + size) ≤ depth) : Goes code addr depth s0 o c 0 stk 0 (v :: stk) :=
  fun pre post hcode s hi => (h pre post hcode s stk hP hi hd).2

theorem Runs.faults {o : Oracle} {c stk : List Nat} {size : Nat} {P : List Nat → Prop}
    (h : Runs code addr depth (withSkip s0 0) o c size P none) (hP : P stk)
    (hd : 8 * (stk.length + size) ≤ depth) : Faults code addr depth s0 o c 0 stk :=
  fun pre post hcode s hi =>
    let ⟨k, t⟩ := h pre post hcode s stk hP hi hd
    ⟨k, t.status, t.rip, t.trace⟩

/-- What running `c` does when nothing is skipped: pushes the value, or traps. -/
def Outcome (code : List Nat) (addr depth : Nat) (s0 : State) (o : Oracle) (c stk : List Nat) :
    Option Nat → Prop
  | some v => Goes code addr depth s0 o c 0 stk 0 (v :: stk)
  | none => Faults code addr depth s0 o c 0 stk

theorem runs_of {o : Oracle} {c : List Nat} {size : Nat} {res : Option Nat} {P : List Nat → Prop}
    (hv : ∀ v, res = some v → v < two64)
    (h : ∀ stk : List Nat, P stk → 8 * (stk.length + size) ≤ depth →
      Outcome code addr depth s0 o c stk res) :
    Runs code addr depth (withSkip s0 0) o c size P res := by
  intro pre post hcode s stk hP hi hd
  have := h stk hP hd
  cases res with
  | none =>
    obtain ⟨k, t⟩ := this pre post hcode s hi
    exact ⟨k, t.status, t.rip, t.trace⟩
  | some v => exact ⟨hv v rfl, this pre post hcode s hi⟩

include h0 hb in
/-- The guard: into the operator's code, or over it. -/
theorem run_guard {s : State} {d : Nat} {stk c pre post : List Nat}
    (h : Inv addr depth (withSkip s0 d) s pre.length stk) (hcode : code = pre ++ guarded c ++ post)
    (hd : d < two64) (hc : c.length < 32) :
    Inv addr depth (withSkip s0 d) (run o 2 s)
      (bif Nat.beq d 0 then pre.length + 5 else pre.length + 5 + c.length) stk := by
  have hl : pre.length + 5 + c.length ≤ code.length := by
    rw [hcode]; simp [guarded, guardCode]; omega
  have h1c : code = pre ++ [0x4D, 0x85, 0xDB] ++ ([0x75, c.length] ++ c ++ post) := by
    rw [hcode]; simp only [guarded, guardCode, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨h1, hz, _⟩ := do_test (atEntry_skip h0 d) hb o (r := 11) h h1c rfl (by rfl) (by decide)
    (skip_of h0 h) hd
  have h2c : code = (pre ++ [0x4D, 0x85, 0xDB]) ++ [0x75, c.length] ++ (c ++ post) := by
    rw [h1c]; simp only [List.append_assoc]
  have hdec : decode [0x75, c.length] = some (.jcc 5 c.length, 2) := by
    have : ∀ n, n < 32 → decode [0x75, n] = some (.jcc 5 n, 2) := fun n hn => by
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
      | n + 32, hn => omega
    exact this _ hc
  have ht : (step o s).flags.test 5 = some (!Nat.beq d 0) := by
    show (match (step o s).flags.zf with | some v => some (!v) | none => none) = _
    rw [hz]
  obtain ⟨h3, _, _⟩ := do_jcc (atEntry_skip h0 d) hb o (cc := 5) (rel := c.length) h1 h2c
    (by rw [List.length_append]) hdec rfl ht (by omega)
  show Inv addr depth (withSkip s0 d) (step o (step o s)) _ stk
  cases hz0 : Nat.beq d 0
  · rw [hz0] at h3; exact h3
  · rw [hz0] at h3; exact h3

include h0 hb in
theorem skips_guarded {c : List Nat} (hc : c.length < 32) (d : Nat) (stk : List Nat) (hd0 : 0 < d)
    (hd : d < two64) : Goes code addr depth s0 o (guarded c) d stk d stk := by
  intro pre post hcode s h
  have g := run_guard h0 hb o h hcode hd hc
  rw [beq_false (by omega : d ≠ 0)] at g
  refine ⟨2, ?_⟩
  have e : pre.length + (guarded c).length = pre.length + 5 + c.length := by
    simp [guarded, guardCode]; omega
  rw [e]; exact g

include h0 hb in
/-- An operator's guarded code, when nothing is skipped. -/
theorem op_guarded {opc : List Nat} {n : Nat} {f : Nat → Nat → Option Nat} (hc : opc.length < 32)
    (hop : ∀ (s : State) (x y : Nat) (stk pre post : List Nat), code = pre ++ opc ++ post →
      Inv addr depth (withSkip s0 0) s pre.length (y :: x :: stk) → x < two64 → y < two64 →
      match f x y with
      | some v => v < two64 ∧
          Inv addr depth (withSkip s0 0) (run o n s) (pre.length + opc.length) (v :: stk)
      | none => Traps code addr (withSkip s0 0) (run o n s))
    (s : State) (x y : Nat) (stk pre post : List Nat) (hcode : code = pre ++ guarded opc ++ post)
    (h : Inv addr depth (withSkip s0 0) s pre.length (y :: x :: stk)) (hx : x < two64)
    (hy : y < two64) :
    match f x y with
    | some v => v < two64 ∧
        Inv addr depth (withSkip s0 0) (run o (2 + n) s) (pre.length + (guarded opc).length) (v :: stk)
    | none => Traps code addr (withSkip s0 0) (run o (2 + n) s) := by
  have h1 := run_guard h0 hb o h hcode (by decide) hc
  have hc1 : code = (pre ++ guardCode opc.length) ++ opc ++ post := by
    rw [hcode]; simp only [guarded, List.append_assoc]
  have hl1 : (pre ++ guardCode opc.length).length = pre.length + 5 := by
    rw [List.length_append]; rfl
  have h2 := hop (run o 2 s) x y stk (pre ++ guardCode opc.length) post hc1 (hl1 ▸ h1) hx hy
  have e : pre.length + (guarded opc).length = (pre ++ guardCode opc.length).length + opc.length := by
    simp [guarded, guardCode]; omega
  rw [run_add]
  revert h2
  cases f x y with
  | none => exact id
  | some v =>
    intro h2
    exact ⟨h2.1, e ▸ h2.2⟩

include h0 hb in
theorem goes_if_skip (d : Nat) (hd0 : 0 < d) (hd : d + 1 < two64) (stk : List Nat) :
    Goes code addr depth s0 o ifCode d stk (d + 1) stk := by
  intro pre post hcode s h
  have hl : pre.length + 26 ≤ code.length := by rw [hcode]; simp [ifCode] <;> omega
  have off : ∀ k, k ≤ 26 → (pre ++ ifCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [ifCode] <;> omega
  obtain ⟨h1, hz, _⟩ := do_test (atEntry_skip h0 d) hb o (r := 11) h
    (split_code hcode (show ifCode = ifCode.take 0 ++ [0x4D, 0x85, 0xDB] ++ ifCode.drop 3 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (skip_of h0 h) (by omega)
  have t1 : (step o s).flags.test 4 = some false := by
    show (step o s).flags.zf = _
    rw [hz, beq_false (by omega : d ≠ 0)]
  obtain ⟨h2, _, _⟩ := do_jcc (atEntry_skip h0 d) hb o (cc := 4) (rel := 9) h1
    (split_code hcode (show ifCode = ifCode.take 3 ++ [0x74, 0x09] ++ ifCode.drop 5 from rfl))
    (off 3 (by omega)) (by rfl) rfl t1 (by show pre.length + 3 + 2 + 9 ≤ code.length; omega)
  have h3 := do_addSkip h0 hb o h2
    (split_code hcode (show ifCode = ifCode.take 5 ++ [0x49, 0x83, 0xC3, 0x01] ++ ifCode.drop 9 from rfl))
    (off 5 (by omega)) hd
  have h4 := do_jmp (atEntry_skip h0 (d + 1)) hb o (rel := 12) h3
    (split_code hcode
      (show ifCode = ifCode.take 9 ++ [0xE9, 0x0C, 0x00, 0x00, 0x00] ++ ifCode.drop 14 from rfl))
    (off 9 (by omega)) (by rfl) rfl (by show pre.length + 9 + 5 + 12 ≤ code.length; omega)
  exact ⟨4, h4⟩

include h0 hb in
theorem goes_if (x : Nat) (hx : x < two64) (stk : List Nat) :
    Goes code addr depth s0 o ifCode 0 (x :: stk) (bif Nat.beq x 0 then 1 else 0) stk := by
  intro pre post hcode s h
  have hl : pre.length + 26 ≤ code.length := by rw [hcode]; simp [ifCode] <;> omega
  have off : ∀ k, k ≤ 26 → (pre ++ ifCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [ifCode] <;> omega
  obtain ⟨h1, hz, _⟩ := do_test (atEntry_skip h0 0) hb o (r := 11) h
    (split_code hcode (show ifCode = ifCode.take 0 ++ [0x4D, 0x85, 0xDB] ++ ifCode.drop 3 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (skip_of h0 h) (by decide)
  have t1 : (step o s).flags.test 4 = some true := by
    show (step o s).flags.zf = _
    rw [hz]; rfl
  obtain ⟨h2, _, _⟩ := do_jcc (atEntry_skip h0 0) hb o (cc := 4) (rel := 9) h1
    (split_code hcode (show ifCode = ifCode.take 3 ++ [0x74, 0x09] ++ ifCode.drop 5 from rfl))
    (off 3 (by omega)) (by rfl) rfl t1 (by show pre.length + 3 + 2 + 9 ≤ code.length; omega)
  obtain ⟨h3, hax, _⟩ := do_pop (atEntry_skip h0 0) hb o (r := 0) h2
    (split_code hcode (show ifCode = ifCode.take 14 ++ [0x58] ++ ifCode.drop 15 from rfl))
    (off 14 (by omega)) (by rfl) (by decide) (Or.inl rfl)
  obtain ⟨h4, hz4, _⟩ := do_test (atEntry_skip h0 0) hb o (r := 0) h3
    (split_code hcode (show ifCode = ifCode.take 15 ++ [0x48, 0x85, 0xC0] ++ ifCode.drop 18 from rfl))
    (off 15 (by omega)) (by rfl) (by decide) hax hx
  have t4 : (step o (step o (step o (step o s)))).flags.test 5 = some (!Nat.beq x 0) := by
    show (match (step o (step o (step o (step o s)))).flags.zf with
      | some v => some (!v) | none => none) = _
    rw [hz4]
  obtain ⟨h5, _, _⟩ := do_jcc (atEntry_skip h0 0) hb o (cc := 5) (rel := 6) h4
    (split_code hcode (show ifCode = ifCode.take 18 ++ [0x75, 0x06] ++ ifCode.drop 20 from rfl))
    (off 18 (by omega)) (by rfl) rfl t4 (by show pre.length + 18 + 2 + 6 ≤ code.length; omega)
  cases hz0 : Nat.beq x 0
  · rw [hz0] at h5; exact ⟨5, h5⟩
  · rw [hz0] at h5
    have h6 := do_movSkip h0 hb o h5
      (split_code hcode
        (show ifCode = ifCode.take 20 ++ [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00] ++ ifCode.drop 26 from rfl))
      (off 20 (by omega))
    exact ⟨6, h6⟩

include h0 hb in
theorem goes_else (d : Nat) (hd : d < two64) (stk : List Nat) :
    Goes code addr depth s0 o elseCode d stk
      (bif Nat.beq d 0 then 1 else bif Nat.beq d 1 then 0 else d) stk := by
  intro pre post hcode s h
  have hl : pre.length + 22 ≤ code.length := by rw [hcode]; simp [elseCode] <;> omega
  have off : ∀ k, k ≤ 22 → (pre ++ elseCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [elseCode] <;> omega
  obtain ⟨h1, t7, t4⟩ := do_cmpSkip h0 hb o h
    (split_code hcode
      (show elseCode = elseCode.take 0 ++ [0x49, 0x83, 0xFB, 0x01] ++ elseCode.drop 4 from rfl))
    (off 0 (by omega)) hd
  obtain ⟨h2, f2, _⟩ := do_jcc (atEntry_skip h0 d) hb o (cc := 7) (rel := 16) h1
    (split_code hcode (show elseCode = elseCode.take 4 ++ [0x77, 0x10] ++ elseCode.drop 6 from rfl))
    (off 4 (by omega)) (by rfl) rfl t7 (by show pre.length + 4 + 2 + 16 ≤ code.length; omega)
  rcases d with _ | _ | n
  · obtain ⟨h3, _, _⟩ := do_jcc (atEntry_skip h0 0) hb o (cc := 4) (rel := 11) h2
      (split_code hcode (show elseCode = elseCode.take 6 ++ [0x74, 0x0B] ++ elseCode.drop 8 from rfl))
      (off 6 (by omega)) (by rfl) rfl (f2 ▸ t4)
      (by show pre.length + 6 + 2 + 11 ≤ code.length; omega)
    have h4 := do_movSkip h0 hb o h3
      (split_code hcode (show elseCode =
        elseCode.take 8 ++ [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00] ++ elseCode.drop 14 from rfl))
      (off 8 (by omega))
    have h5 := do_jmp (atEntry_skip h0 1) hb o (rel := 3) h4
      (split_code hcode
        (show elseCode = elseCode.take 14 ++ [0xE9, 0x03, 0x00, 0x00, 0x00] ++ elseCode.drop 19 from rfl))
      (off 14 (by omega)) (by rfl) rfl (by show pre.length + 14 + 5 + 3 ≤ code.length; omega)
    exact ⟨5, h5⟩
  · obtain ⟨h3, _, _⟩ := do_jcc (atEntry_skip h0 1) hb o (cc := 4) (rel := 11) h2
      (split_code hcode (show elseCode = elseCode.take 6 ++ [0x74, 0x0B] ++ elseCode.drop 8 from rfl))
      (off 6 (by omega)) (by rfl) rfl (f2 ▸ t4)
      (by show pre.length + 6 + 2 + 11 ≤ code.length; omega)
    have h4 := do_xorSkip (atEntry_skip h0 1) hb o h3
      (split_code hcode (show elseCode = elseCode.take 19 ++ [0x45, 0x31, 0xDB] ++ elseCode.drop 22 from rfl))
      (off 19 (by omega))
    rw [withSkip_withSkip] at h4
    exact ⟨4, h4⟩
  · have e : (!(Nat.blt (n + 2) 1 || Nat.beq (n + 2) 1)) = true := by
      rw [blt_false' (by omega : 1 ≤ n + 2), beq_false (by omega : n + 2 ≠ 1)]; rfl
    rw [e] at h2
    exact ⟨2, h2⟩

include h0 hb in
theorem goes_fi (d : Nat) (hd : d < two64) (stk : List Nat) :
    Goes code addr depth s0 o fiCode d stk (d - 1) stk := by
  intro pre post hcode s h
  have hl : pre.length + 9 ≤ code.length := by rw [hcode]; simp [fiCode] <;> omega
  have off : ∀ k, k ≤ 9 → (pre ++ fiCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [fiCode] <;> omega
  obtain ⟨h1, hz, _⟩ := do_test (atEntry_skip h0 d) hb o (r := 11) h
    (split_code hcode (show fiCode = fiCode.take 0 ++ [0x4D, 0x85, 0xDB] ++ fiCode.drop 3 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (skip_of h0 h) hd
  have t1 : (step o s).flags.test 4 = some (Nat.beq d 0) := hz
  obtain ⟨h2, _, _⟩ := do_jcc (atEntry_skip h0 d) hb o (cc := 4) (rel := 4) h1
    (split_code hcode (show fiCode = fiCode.take 3 ++ [0x74, 0x04] ++ fiCode.drop 5 from rfl))
    (off 3 (by omega)) (by rfl) rfl t1 (by show pre.length + 3 + 2 + 4 ≤ code.length; omega)
  match d, hd with
  | 0, _ => exact ⟨2, h2⟩
  | n + 1, hd =>
    have h3 := do_subSkip h0 hb o h2
      (split_code hcode (show fiCode = fiCode.take 5 ++ [0x49, 0x83, 0xEB, 0x01] ++ fiCode.drop 9 from rfl))
      (off 5 (by omega)) hd (by omega)
    exact ⟨3, h3⟩

/-- While skipping, the code `c` does nothing. -/
def Skips (code : List Nat) (addr depth : Nat) (s0 : State) (o : Oracle) (c : List Nat)
    (size : Nat) : Prop :=
  ∀ (d : Nat) (stk : List Nat), 0 < d → d + size < two64 → Goes code addr depth s0 o c d stk d stk

include h0 hb in
/-- `pop r10; xor eax, eax; push rax; push r10`: the index under the accumulator. -/
theorem goes_setup (a n : Nat) (stk : List Nat) (ha : a < two64) (hd : 8 * (stk.length + 3) ≤ depth) :
    Goes code addr depth s0 o (guarded setupCode) 0 (a :: n :: stk) 0 (a :: 0 :: n :: stk) := by
  intro pre post hcode s h
  have g := run_guard h0 hb o h hcode (by decide) (show setupCode.length < 32 by decide)
  have g' : Inv addr depth (withSkip s0 0) (run o 2 s) (pre.length + 5) (a :: n :: stk) := g
  have hc : code = (pre ++ guardCode 7) ++ setupCode ++ post := by
    rw [hcode]; simp only [guarded, List.append_assoc]; rfl
  have off : ∀ k, k ≤ 7 → (pre ++ guardCode 7 ++ setupCode.take k).length = pre.length + 5 + k :=
    fun k hk => by
      rw [List.length_append, List.length_append, List.length_take]; simp [guardCode, setupCode] <;> omega
  have h0' := atEntry_skip h0 0
  obtain ⟨h1, r1, _⟩ := do_pop h0' hb o (r := 10) g'
    (split_code hc (show setupCode = setupCode.take 0 ++ [0x41, 0x5A] ++ setupCode.drop 2 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (Or.inr rfl)
  obtain ⟨h2, r2, k2⟩ := do_zero h0' hb o h1
    (split_code hc (show setupCode = setupCode.take 2 ++ [0x31, 0xC0] ++ setupCode.drop 4 from rfl))
    (off 2 (by omega))
  have c3 := split_code hc (show setupCode = setupCode.take 4 ++ [0x50] ++ setupCode.drop 5 from rfl)
  have dp : decode [0x50] = some (.push 0, 1) := by rfl
  have h3 := do_push h0' hb o (r := 0) (v := 0) h2 c3 (off 4 (by omega)) dp (by decide) r2 (by decide)
    (by simp only [List.length_cons]; omega)
  have k3 := push_reg h0' hb o (r' := 10) h2 c3 (off 4 (by omega)) dp (by decide) (by decide)
  have h4 := do_push h0' hb o (r := 10) (v := a) h3
    (split_code hc (show setupCode = setupCode.take 5 ++ [0x41, 0x52] ++ setupCode.drop 7 from rfl))
    (off 5 (by omega)) (by rfl) (by decide) (by rw [k3, k2]; exact r1) ha
    (by simp only [List.length_cons]; omega)
  refine ⟨6, ?_⟩
  have e : pre.length + (guarded setupCode).length = pre.length + 5 + 5 + 2 := by
    simp [guarded, guardCode, setupCode]
  rw [e]
  exact h4

include h0 hb in
/-- Running the head of a `fold`: on to `top`. -/
theorem goes_enter {s : State} {stk pre post : List Nat} (hcode : code = pre ++ enterCode ++ post)
    (h : Inv addr depth (withSkip s0 0) s pre.length stk) :
    Inv addr depth (withSkip s0 0) (run o 2 s) (pre.length + 14) stk := by
  have hl : pre.length + 45 ≤ code.length := by rw [hcode]; simp [enterCode] <;> omega
  have off : ∀ k, k ≤ 45 → (pre ++ enterCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [enterCode] <;> omega
  have h0' := atEntry_skip h0 0
  obtain ⟨h1, hz, _⟩ := do_test h0' hb o (r := 11) h
    (split_code hcode (show enterCode = enterCode.take 0 ++ [0x4D, 0x85, 0xDB] ++ enterCode.drop 3 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (skip_of h0 h) (by decide)
  have t1 : (step o s).flags.test 4 = some true := by
    show (step o s).flags.zf = _
    rw [hz]; rfl
  obtain ⟨h2, _, _⟩ := do_jcc h0' hb o (cc := 4) (rel := 9) h1
    (split_code hcode (show enterCode = enterCode.take 3 ++ [0x74, 0x09] ++ enterCode.drop 5 from rfl))
    (off 3 (by omega)) (by rfl) rfl t1 (by (try simp only [List.length_cons, List.length_nil]); omega)
  exact h2

include h0 hb in
/-- Skipped, the head counts the `fold` and jumps over `nextCode` to the body. -/
theorem goes_enter_skip (d : Nat) (hd0 : 0 < d) (hd : d + 1 < two64) (stk : List Nat) :
    Goes code addr depth s0 o (enterCode ++ nextCode) d stk (d + 1) stk := by
  intro pre post hcode s h
  have hc : code = pre ++ enterCode ++ (nextCode ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have hl : pre.length + 61 ≤ code.length := by rw [hcode]; simp [enterCode, nextCode] <;> omega
  have off : ∀ k, k ≤ 45 → (pre ++ enterCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [enterCode] <;> omega
  obtain ⟨h1, hz, _⟩ := do_test (atEntry_skip h0 d) hb o (r := 11) h
    (split_code hc (show enterCode = enterCode.take 0 ++ [0x4D, 0x85, 0xDB] ++ enterCode.drop 3 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (skip_of h0 h) (by omega)
  have t1 : (step o s).flags.test 4 = some false := by
    show (step o s).flags.zf = _
    rw [hz, beq_false (by omega : d ≠ 0)]
  obtain ⟨h2, _, _⟩ := do_jcc (atEntry_skip h0 d) hb o (cc := 4) (rel := 9) h1
    (split_code hc (show enterCode = enterCode.take 3 ++ [0x74, 0x09] ++ enterCode.drop 5 from rfl))
    (off 3 (by omega)) (by rfl) rfl t1 (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_false] at h2
  have h3 := do_addSkip h0 hb o h2
    (split_code hc (show enterCode = enterCode.take 5 ++ [0x49, 0x83, 0xC3, 0x01] ++ enterCode.drop 9 from rfl))
    (off 5 (by omega)) hd
  have h4 := do_jmp (atEntry_skip h0 (d + 1)) hb o (rel := 47) h3
    (split_code hc (show enterCode = enterCode.take 9 ++ [0xE9, 0x2F, 0x00, 0x00, 0x00] ++ enterCode.drop 14 from rfl))
    (off 9 (by omega)) (by rfl) rfl (by (try simp only [List.length_cons, List.length_nil]); omega)
  refine ⟨4, ?_⟩
  have e : pre.length + (enterCode ++ nextCode).length = pre.length + 9 + 5 + 47 := by
    simp [enterCode, nextCode]
  rw [e]
  exact h4

include h0 hb in
/-- From `top`, the index below the count: the body is called. -/
theorem goes_call {s : State} {acc i n : Nat} {stk pre post : List Nat}
    (hcode : code = pre ++ (enterCode ++ nextCode) ++ post)
    (h : Inv addr depth (withSkip s0 0) s (pre.length + 14) (acc :: i :: n :: stk))
    (hin : i < n) (hn : n < two64) (hd : 8 * (stk.length + 4) ≤ depth) :
    Inv addr depth (withSkip s0 0) (run o 5 s) (pre.length + 61)
      ((addr + (pre.length + 45)) :: acc :: i :: n :: stk) := by
  have hc : code = pre ++ enterCode ++ (nextCode ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have hl : pre.length + 61 ≤ code.length := by rw [hcode]; simp [enterCode, nextCode] <;> omega
  have off : ∀ k, k ≤ 45 → (pre ++ enterCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [enterCode] <;> omega
  have h0' := atEntry_skip h0 0
  obtain ⟨h1, r1, _⟩ := do_loadSp h0' hb o (r := 0) (k := 1) (v := i) h
    (split_code hc (show enterCode = enterCode.take 14 ++ [0x48, 0x8B, 0x44, 0x24, 0x08] ++ enterCode.drop 19 from rfl))
    (off 14 (by omega)) (by rfl) (by decide) (Or.inl rfl) rfl (by omega)
  obtain ⟨h2, r2, k2⟩ := do_loadSp h0' hb o (r := 10) (k := 2) (v := n) h1
    (split_code hc (show enterCode = enterCode.take 19 ++ [0x4C, 0x8B, 0x54, 0x24, 0x10] ++ enterCode.drop 24 from rfl))
    (off 19 (by omega)) (by rfl) (by decide) (Or.inr rfl) rfl hn
  obtain ⟨h3, hf⟩ := do_cmp h0' hb o h2
    (split_code hc (show enterCode = enterCode.take 24 ++ [0x4C, 0x39, 0xD0] ++ enterCode.drop 27 from rfl))
    (off 24 (by omega)) (by rfl) (by decide) ((k2 0 (by decide)).trans r1) r2
  have t3 : (step o (step o (step o s))).flags.test 2 = some true := by
    rw [hf]
    show some (Nat.blt (i % two64) (n % two64)) = _
    rw [Nat.mod_eq_of_lt (by omega : i < two64), Nat.mod_eq_of_lt hn, Nat.blt_eq.mpr hin]
  obtain ⟨h4, _, _⟩ := do_jcc h0' hb o (cc := 2) (rel := 11) h3
    (split_code hc (show enterCode = enterCode.take 27 ++ [0x72, 0x0B] ++ enterCode.drop 29 from rfl))
    (off 27 (by omega)) (by rfl) rfl t3 (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_true] at h4
  have h5 := do_call h0' hb o (rel := 16) h4
    (split_code hc (show enterCode = enterCode.take 40 ++ [0xE8, 0x10, 0x00, 0x00, 0x00] ++ [] from rfl))
    (off 40 (by omega)) (by rfl) rfl (by (try simp only [List.length_cons, List.length_nil]); omega) (by simp only [List.length_cons]; omega)
  have e0 : pre.length + 14 + [0x48, 0x8B, 0x44, 0x24, 0x08].length +
      [0x4C, 0x8B, 0x54, 0x24, 0x10].length + [0x4C, 0x39, 0xD0].length = pre.length + 27 := rfl
  have e1 : addr + (pre.length + 27 + 2 + 11) + 5 = addr + (pre.length + 45) := by omega
  have e2 : pre.length + 27 + 2 + 11 + 5 + 16 = pre.length + 61 := by omega
  rw [e0, e1, e2] at h5
  exact h5

include h0 hb in
/-- From `top`, the index at the count: skip the body. -/
theorem goes_finish {s : State} {acc i n : Nat} {stk pre post : List Nat}
    (hcode : code = pre ++ (enterCode ++ nextCode) ++ post)
    (h : Inv addr depth (withSkip s0 0) s (pre.length + 14) (acc :: i :: n :: stk))
    (hin : n ≤ i) (hi : i < two64) (hn : n < two64) :
    Inv addr depth (withSkip s0 1) (run o 6 s) (pre.length + 61) (acc :: i :: n :: stk) := by
  have hc : code = pre ++ enterCode ++ (nextCode ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have hl : pre.length + 61 ≤ code.length := by rw [hcode]; simp [enterCode, nextCode] <;> omega
  have off : ∀ k, k ≤ 45 → (pre ++ enterCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [enterCode] <;> omega
  have h0' := atEntry_skip h0 0
  obtain ⟨h1, r1, _⟩ := do_loadSp h0' hb o (r := 0) (k := 1) (v := i) h
    (split_code hc (show enterCode = enterCode.take 14 ++ [0x48, 0x8B, 0x44, 0x24, 0x08] ++ enterCode.drop 19 from rfl))
    (off 14 (by omega)) (by rfl) (by decide) (Or.inl rfl) rfl hi
  obtain ⟨h2, r2, k2⟩ := do_loadSp h0' hb o (r := 10) (k := 2) (v := n) h1
    (split_code hc (show enterCode = enterCode.take 19 ++ [0x4C, 0x8B, 0x54, 0x24, 0x10] ++ enterCode.drop 24 from rfl))
    (off 19 (by omega)) (by rfl) (by decide) (Or.inr rfl) rfl hn
  obtain ⟨h3, hf⟩ := do_cmp h0' hb o h2
    (split_code hc (show enterCode = enterCode.take 24 ++ [0x4C, 0x39, 0xD0] ++ enterCode.drop 27 from rfl))
    (off 24 (by omega)) (by rfl) (by decide) ((k2 0 (by decide)).trans r1) r2
  have t3 : (step o (step o (step o s))).flags.test 2 = some false := by
    rw [hf]
    show some (Nat.blt (i % two64) (n % two64)) = _
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn, blt_false' hin]
  obtain ⟨h4, _, _⟩ := do_jcc h0' hb o (cc := 2) (rel := 11) h3
    (split_code hc (show enterCode = enterCode.take 27 ++ [0x72, 0x0B] ++ enterCode.drop 29 from rfl))
    (off 27 (by omega)) (by rfl) rfl t3 (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_false] at h4
  have h5 := do_movSkip h0 hb o h4
    (split_code hc (show enterCode = enterCode.take 29 ++ [0x41, 0xBB, 0x01, 0x00, 0x00, 0x00] ++ enterCode.drop 35 from rfl))
    (off 29 (by omega))
  have h6 := do_jmp (atEntry_skip h0 1) hb o (rel := 21) h5
    (split_code hc (show enterCode = enterCode.take 35 ++ [0xE9, 0x15, 0x00, 0x00, 0x00] ++ enterCode.drop 40 from rfl))
    (off 35 (by omega)) (by rfl) rfl (by (try simp only [List.length_cons, List.length_nil]); omega)
  have e0 : pre.length + 14 + [0x48, 0x8B, 0x44, 0x24, 0x08].length +
      [0x4C, 0x8B, 0x54, 0x24, 0x10].length + [0x4C, 0x39, 0xD0].length = pre.length + 27 := rfl
  have e : pre.length + 27 + 2 + 6 + 5 + 21 = pre.length + 61 := by omega
  rw [e0, e] at h6
  exact h6

include h0 hb in
/-- After the body returns with `v` in rax: `v` is the accumulator, the index goes up, back to
    `top`. -/
theorem goes_back {s : State} {acc i n v : Nat} {stk pre post : List Nat}
    (hcode : code = pre ++ (enterCode ++ nextCode) ++ post)
    (h : Inv addr depth (withSkip s0 0) s (pre.length + 45) (acc :: i :: n :: stk))
    (hv : s.reg 0 = v) (hvb : v < two64) (hi : i + 1 < two64) (hd : 8 * (stk.length + 4) ≤ depth) :
    Inv addr depth (withSkip s0 0) (run o 6 s) (pre.length + 14) (v :: (i + 1) :: n :: stk) := by
  have hc : code = (pre ++ enterCode) ++ nextCode ++ post := by
    rw [hcode]; simp only [List.append_assoc]
  have hl : pre.length + 61 ≤ code.length := by rw [hcode]; simp [enterCode, nextCode] <;> omega
  have off : ∀ k, k ≤ 16 → (pre ++ enterCode ++ nextCode.take k).length = pre.length + 45 + k :=
    fun k hk => by
      rw [List.length_append, List.length_append, List.length_take]; simp [enterCode, nextCode] <;> omega
  have h0' := atEntry_skip h0 0
  obtain ⟨h1, _, k1⟩ := do_pop h0' hb o (r := 10) h
    (split_code hc (show nextCode = nextCode.take 0 ++ [0x41, 0x5A] ++ nextCode.drop 2 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (Or.inr rfl)
  obtain ⟨h2, r2, k2⟩ := do_pop h0' hb o (r := 10) h1
    (split_code hc (show nextCode = nextCode.take 2 ++ [0x41, 0x5A] ++ nextCode.drop 4 from rfl))
    (off 2 (by omega)) (by rfl) (by decide) (Or.inr rfl)
  obtain ⟨h3, r3, k3⟩ := do_inc h0' hb o h2
    (split_code hc (show nextCode = nextCode.take 4 ++ [0x49, 0x83, 0xC2, 0x01] ++ nextCode.drop 8 from rfl))
    (off 4 (by omega)) r2 hi
  have c4 := split_code hc (show nextCode = nextCode.take 8 ++ [0x41, 0x52] ++ nextCode.drop 10 from rfl)
  have d4 : decode [0x41, 0x52] = some (.push 10, 2) := by rfl
  have h4 := do_push h0' hb o (r := 10) (v := i + 1) h3 c4 (off 8 (by omega)) d4 (by decide) r3 hi
    (by simp only [List.length_cons]; omega)
  have k4 := push_reg h0' hb o (r' := 0) h3 c4 (off 8 (by omega)) d4 (by decide) (by decide)
  have h5 := do_push h0' hb o (r := 0) (v := v) h4
    (split_code hc (show nextCode = nextCode.take 10 ++ [0x50] ++ nextCode.drop 11 from rfl))
    (off 10 (by omega)) (by rfl) (by decide)
    (by rw [k4, k3, k2 0 (by decide) (by decide), k1 0 (by decide) (by decide)]; exact hv) hvb
    (by simp only [List.length_cons]; omega)
  have h6 := do_jmpBack h0' hb o (off' := pre.length + 14) (rel := 18446744073709551569) h5
    (split_code hc (show nextCode = nextCode.take 11 ++ [0xE9, 0xD1, 0xFF, 0xFF, 0xFF] ++ [] from rfl))
    (off 11 (by omega)) (by rfl) rfl (by (try simp only [List.length_cons, List.length_nil]); unfold two64; omega) (by omega)
  exact h6

include h0 hb in
/-- The end of a running body: its value goes to rax and it returns to the loop. -/
theorem goes_ret {s : State} {v off' : Nat} {stk pre post : List Nat}
    (hcode : code = pre ++ closeCode ++ post)
    (h : Inv addr depth (withSkip s0 0) s pre.length (v :: (addr + off') :: stk)) :
    Inv addr depth (withSkip s0 0) (run o 5 s) off' stk ∧ (run o 5 s).reg 0 = v := by
  have hl : pre.length + 20 ≤ code.length := by rw [hcode]; simp [closeCode] <;> omega
  have off : ∀ k, k ≤ 20 → (pre ++ closeCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [closeCode] <;> omega
  have h0' := atEntry_skip h0 0
  obtain ⟨h1, t7, t4⟩ := do_cmpSkip h0 hb o h
    (split_code hcode (show closeCode = closeCode.take 0 ++ [0x49, 0x83, 0xFB, 0x01] ++ closeCode.drop 4 from rfl))
    (off 0 (by omega)) (by decide)
  obtain ⟨h2, f2, _⟩ := do_jcc h0' hb o (cc := 7) (rel := 10) (c := false) h1
    (split_code hcode (show closeCode = closeCode.take 4 ++ [0x77, 0x0A] ++ closeCode.drop 6 from rfl))
    (off 4 (by omega)) (by rfl) rfl (by rw [t7]; rfl) (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_false] at h2
  obtain ⟨h3, _, _⟩ := do_jcc h0' hb o (cc := 4) (rel := 2) (c := false) h2
    (split_code hcode (show closeCode = closeCode.take 6 ++ [0x74, 0x02] ++ closeCode.drop 8 from rfl))
    (off 6 (by omega)) (by rfl) rfl (by rw [f2, t4]; rfl) (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_false] at h3
  obtain ⟨h4, r4, _⟩ := do_pop h0' hb o (r := 0) h3
    (split_code hcode (show closeCode = closeCode.take 8 ++ [0x58] ++ closeCode.drop 9 from rfl))
    (off 8 (by omega)) (by rfl) (by decide) (Or.inl rfl)
  obtain ⟨h5, r5⟩ := do_retTo h0' hb o h4
    (split_code hcode (show closeCode = closeCode.take 9 ++ [0xC3] ++ closeCode.drop 10 from rfl))
    (off 9 (by omega))
  exact ⟨h5, r5.trans r4⟩

include h0 hb in
/-- The end of a loop: the index and the count go, the accumulator stays. -/
theorem goes_done {s : State} {acc i n : Nat} {stk pre post : List Nat}
    (hcode : code = pre ++ closeCode ++ post)
    (h : Inv addr depth (withSkip s0 1) s pre.length (acc :: i :: n :: stk)) (hacc : acc < two64)
    (hd : 8 * (stk.length + 3) ≤ depth) :
    Inv addr depth (withSkip s0 0) (run o 8 s) (pre.length + 20) (acc :: stk) := by
  have hl : pre.length + 20 ≤ code.length := by rw [hcode]; simp [closeCode] <;> omega
  have off : ∀ k, k ≤ 20 → (pre ++ closeCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [closeCode] <;> omega
  have h0' := atEntry_skip h0 1
  obtain ⟨h1, t7, t4⟩ := do_cmpSkip h0 hb o h
    (split_code hcode (show closeCode = closeCode.take 0 ++ [0x49, 0x83, 0xFB, 0x01] ++ closeCode.drop 4 from rfl))
    (off 0 (by omega)) (by decide)
  obtain ⟨h2, f2, _⟩ := do_jcc h0' hb o (cc := 7) (rel := 10) (c := false) h1
    (split_code hcode (show closeCode = closeCode.take 4 ++ [0x77, 0x0A] ++ closeCode.drop 6 from rfl))
    (off 4 (by omega)) (by rfl) rfl (by rw [t7]; rfl) (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_false] at h2
  obtain ⟨h3, _, _⟩ := do_jcc h0' hb o (cc := 4) (rel := 2) (c := true) h2
    (split_code hcode (show closeCode = closeCode.take 6 ++ [0x74, 0x02] ++ closeCode.drop 8 from rfl))
    (off 6 (by omega)) (by rfl) rfl (by rw [f2, t4]; rfl) (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_true] at h3
  obtain ⟨h4, r4, _⟩ := do_pop h0' hb o (r := 0) h3
    (split_code hcode (show closeCode = closeCode.take 10 ++ [0x58] ++ closeCode.drop 11 from rfl))
    (off 10 (by omega)) (by rfl) (by decide) (Or.inl rfl)
  obtain ⟨h5, _, k5⟩ := do_pop h0' hb o (r := 10) h4
    (split_code hcode (show closeCode = closeCode.take 11 ++ [0x41, 0x5A] ++ closeCode.drop 13 from rfl))
    (off 11 (by omega)) (by rfl) (by decide) (Or.inr rfl)
  obtain ⟨h6, _, k6⟩ := do_pop h0' hb o (r := 10) h5
    (split_code hcode (show closeCode = closeCode.take 13 ++ [0x41, 0x5A] ++ closeCode.drop 15 from rfl))
    (off 13 (by omega)) (by rfl) (by decide) (Or.inr rfl)
  have c7 := split_code hcode (show closeCode = closeCode.take 15 ++ [0x50] ++ closeCode.drop 16 from rfl)
  have d7 : decode [0x50] = some (.push 0, 1) := by rfl
  have h7 := do_push h0' hb o (r := 0) (v := acc) h6 c7 (off 15 (by omega)) d7 (by decide)
    (by rw [k6 0 (by decide) (by decide), k5 0 (by decide) (by decide)]; exact r4) hacc
    (by omega)
  have h8 := do_subSkip h0 hb o h7
    (split_code hcode (show closeCode = closeCode.take 16 ++ [0x49, 0x83, 0xEB, 0x01] ++ closeCode.drop 20 from rfl))
    (off 16 (by omega)) (by decide) (by omega)
  exact h8

include h0 hb in
/-- Skipped with more than this loop to count: one level less. -/
theorem goes_close_skip (d : Nat) (hd0 : 1 < d) (hd : d < two64) (stk : List Nat) :
    Goes code addr depth s0 o closeCode d stk (d - 1) stk := by
  intro pre post hcode s h
  have hl : pre.length + 20 ≤ code.length := by rw [hcode]; simp [closeCode] <;> omega
  have off : ∀ k, k ≤ 20 → (pre ++ closeCode.take k).length = pre.length + k := fun k hk => by
    rw [List.length_append, List.length_take]; simp [closeCode] <;> omega
  obtain ⟨h1, t7, _⟩ := do_cmpSkip h0 hb o h
    (split_code hcode (show closeCode = closeCode.take 0 ++ [0x49, 0x83, 0xFB, 0x01] ++ closeCode.drop 4 from rfl))
    (off 0 (by omega)) hd
  have t7' : (step o s).flags.test 7 = some true := by
    rw [t7, blt_false' (by omega : 1 ≤ d), beq_false (by omega : d ≠ 1)]; rfl
  obtain ⟨h2, _, _⟩ := do_jcc (atEntry_skip h0 d) hb o (cc := 7) (rel := 10) h1
    (split_code hcode (show closeCode = closeCode.take 4 ++ [0x77, 0x0A] ++ closeCode.drop 6 from rfl))
    (off 4 (by omega)) (by rfl) rfl t7' (by (try simp only [List.length_cons, List.length_nil]); omega)
  simp only [Bool.cond_true] at h2
  have h3 := do_subSkip h0 hb o h2
    (split_code hcode (show closeCode = closeCode.take 16 ++ [0x49, 0x83, 0xEB, 0x01] ++ closeCode.drop 20 from rfl))
    (off 16 (by omega)) hd (by omega)
  refine ⟨3, ?_⟩
  have e : pre.length + closeCode.length = pre.length + 16 + 4 := by simp [closeCode]
  rw [e]
  exact h3

include h0 hb in
/-- From `top` with `k` rounds left: the fold's value replaces the loop's three words, or trap. -/
theorem goes_rounds {cb stk pre post : List Nat} {sb n : Nat} {f : Nat → Nat → Option Nat}
    {P : Nat → Nat → List Nat → Prop}
    (hcode : code = pre ++ (enterCode ++ nextCode ++ cb ++ closeCode) ++ post)
    (hbody : ∀ i acc, i < n → acc < two64 → Runs code addr depth (withSkip s0 0) o cb sb (P i acc) (f i acc))
    (hP : ∀ i acc r, P i acc (r :: acc :: i :: n :: stk))
    (hskip : Skips code addr depth s0 o cb sb) (hsb : 1 + sb < two64) (hn : n < two64)
    (hd : 8 * (stk.length + 4 + sb) ≤ depth) :
    ∀ k i acc, i + k = n → acc < two64 → ∀ s,
      Inv addr depth (withSkip s0 0) s (pre.length + 14) (acc :: i :: n :: stk) →
      match iter f k i acc with
      | some v => v < two64 ∧ ∃ m, Inv addr depth (withSkip s0 0) (run o m s)
          (pre.length + (enterCode ++ nextCode ++ cb ++ closeCode).length) (v :: stk)
      | none => ∃ m, Traps code addr (withSkip s0 0) (run o m s) := by
  have hcE : code = pre ++ (enterCode ++ nextCode) ++ (cb ++ closeCode ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have hcb : code = (pre ++ (enterCode ++ nextCode)) ++ cb ++ (closeCode ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have hcc : code = (pre ++ (enterCode ++ nextCode) ++ cb) ++ closeCode ++ post := by
    rw [hcode]; simp only [List.append_assoc]
  have lb : (pre ++ (enterCode ++ nextCode)).length = pre.length + 61 := by
    simp [enterCode, nextCode]
  have lc : (pre ++ (enterCode ++ nextCode) ++ cb).length = pre.length + 61 + cb.length := by
    rw [List.length_append, lb]
  have le : pre.length + (enterCode ++ nextCode ++ cb ++ closeCode).length =
      pre.length + 61 + cb.length + 20 := by
    simp [enterCode, nextCode, closeCode] <;> omega
  intro k
  induction k with
  | zero =>
    intro i acc hik hacc s h
    show acc < two64 ∧ _
    have h1 := goes_finish h0 hb o hcE h (by omega) (by omega) hn
    obtain ⟨m2, h2⟩ := hskip 1 (acc :: i :: n :: stk) (by omega) hsb _ _ hcb _ (lb ▸ h1)
    rw [← List.length_append] at h2
    have h3 := goes_done h0 hb o hcc h2 hacc (by omega)
    refine ⟨hacc, 6 + m2 + 8, ?_⟩
    rw [run_add, run_add, le, ← lc]
    exact h3
  | succ k ih =>
    intro i acc hik hacc s h
    have hin : i < n := by omega
    have h1 := goes_call h0 hb o hcE h hin hn (by omega)
    have hb1 := hbody i acc hin hacc _ _ hcb _ _ (hP i acc _) (lb ▸ h1)
      (by simp only [List.length_cons]; omega)
    show match (match f i acc with | some v => iter f k (i + 1) v | none => none) with
      | some v => v < two64 ∧ ∃ m, Inv addr depth (withSkip s0 0) (run o m s)
          (pre.length + (enterCode ++ nextCode ++ cb ++ closeCode).length) (v :: stk)
      | none => ∃ m, Traps code addr (withSkip s0 0) (run o m s)
    revert hb1
    cases f i acc with
    | none =>
      intro ⟨m, t⟩
      dsimp only
      exact ⟨5 + m, by rw [run_add]; exact t⟩
    | some v =>
      intro ⟨hv, m2, h2⟩
      dsimp only
      rw [← List.length_append] at h2
      obtain ⟨h3, r3⟩ := goes_ret h0 hb o hcc h2
      have h4 := goes_back h0 hb o hcE h3 r3 hv (by omega) (by omega)
      have := ih (i + 1) v (by omega) hv _ h4
      revert this
      cases iter f k (i + 1) v with
      | none =>
        intro ⟨m4, t⟩
        exact ⟨5 + m2 + 5 + 6 + m4, by rw [run_add, run_add, run_add, run_add]; exact t⟩
      | some w =>
        intro ⟨hw, m4, h5⟩
        exact ⟨hw, 5 + m2 + 5 + 6 + m4, by rw [run_add, run_add, run_add, run_add]; exact h5⟩

include h0 hb in
/-- A loop from its head, over the count and the first accumulator. -/
theorem goes_loop {cb stk : List Nat} {sb n a : Nat} {f : Nat → Nat → Option Nat}
    {P : Nat → Nat → List Nat → Prop}
    (hbody : ∀ i acc, i < n → acc < two64 → Runs code addr depth (withSkip s0 0) o cb sb (P i acc) (f i acc))
    (hP : ∀ i acc r, P i acc (r :: acc :: i :: n :: stk))
    (hskip : Skips code addr depth s0 o cb sb) (hsb : 1 + sb < two64) (hn : n < two64) (ha : a < two64)
    (hd : 8 * (stk.length + 4 + sb) ≤ depth) :
    match iter f n 0 a with
    | some v => Goes code addr depth s0 o (enterCode ++ nextCode ++ cb ++ closeCode) 0 (a :: 0 :: n :: stk) 0 (v :: stk)
    | none => Faults code addr depth s0 o (enterCode ++ nextCode ++ cb ++ closeCode) 0 (a :: 0 :: n :: stk) := by
  have r : ∀ (pre post : List Nat), code = pre ++ (enterCode ++ nextCode ++ cb ++ closeCode) ++ post →
      ∀ s, Inv addr depth (withSkip s0 0) s pre.length (a :: 0 :: n :: stk) →
      match iter f n 0 a with
      | some v => v < two64 ∧ ∃ m, Inv addr depth (withSkip s0 0) (run o (2 + m) s)
          (pre.length + (enterCode ++ nextCode ++ cb ++ closeCode).length) (v :: stk)
      | none => ∃ m, Traps code addr (withSkip s0 0) (run o (2 + m) s) := by
    intro pre post hcode s h
    have hce : code = pre ++ enterCode ++ (nextCode ++ cb ++ closeCode ++ post) := by
      rw [hcode]; simp only [List.append_assoc]
    have g := goes_enter h0 hb o hce h
    have := goes_rounds h0 hb o hcode hbody hP hskip hsb hn hd n 0 a (by omega) ha _ g
    revert this
    cases iter f n 0 a with
    | none => intro ⟨m, t⟩; exact ⟨m, by rw [run_add]; exact t⟩
    | some v => intro ⟨hv, m, t⟩; exact ⟨hv, m, by rw [run_add]; exact t⟩
  cases hl : iter f n 0 a with
  | none =>
    intro pre post hcode s h
    have := r pre post hcode s h
    rw [hl] at this
    obtain ⟨m, t⟩ := this
    exact ⟨2 + m, t.status, t.rip, t.trace⟩
  | some v =>
    intro pre post hcode s h
    have := r pre post hcode s h
    rw [hl] at this
    obtain ⟨_, m, t⟩ := this
    exact ⟨2 + m, t⟩

include h0 hb in
/-- `get`: an index below the length reads that element, any other traps. -/
theorem run_get {xs : List UInt32} (hlen : s0.reg 6 = xs.length)
    (hfit : s0.reg 7 + 4 * xs.length ≤ two64)
    (hdata : ∀ (i : Nat) (x : UInt32), xs[i]? = some x → loadLE s0.mem (s0.reg 7 + 4 * i) 4 = x.toNat)
    (hacc : ∀ a, s0.reg 7 ≤ a → a < s0.reg 7 + 4 * xs.length →
      (s0.mem.perm a).readable = true ∧ (a < s0.reg 4 - depth ∨ s0.reg 4 + 8 ≤ a))
    (s : State) (k : Nat) (stk pre post : List Nat) (hcode : code = pre ++ getCode ++ post)
    (h : Inv addr depth s0 s pre.length (k :: stk)) (hk : k < two64) :
    match xs[k]?.map (·.toNat) with
    | some v => v < two64 ∧
        ∃ n, Inv addr depth s0 (run o n s) (pre.length + getCode.length) (v :: stk)
    | none => ∃ n, Traps code addr s0 (run o n s) := by
  have hdeep := h.deep
  simp only [List.length_cons] at hdeep
  have hl : pre.length + 20 ≤ code.length := by
    rw [hcode]; simp [getCode, checkCode, loadCode] <;> omega
  have hc : code = pre ++ checkCode ++ (loadCode ++ post) := by
    rw [hcode]; simp only [getCode, List.append_assoc]
  have off : ∀ j, j ≤ 8 → (pre ++ checkCode.take j).length = pre.length + j := fun j hj => by
    rw [List.length_append, List.length_take]; simp [checkCode] <;> omega
  obtain ⟨h1, r1, k1⟩ := do_pop h0 hb o (r := 0) h
    (split_code hc (show checkCode = checkCode.take 0 ++ [0x58] ++ checkCode.drop 1 from rfl))
    (off 0 (by omega)) (by rfl) (by decide) (Or.inl rfl)
  have r6 : (step o s).reg 6 = xs.length := by
    rw [k1 6 (by decide) (by decide), h.frame 6 (by decide) (by decide) (by decide), hlen]
  obtain ⟨h2, hf, k2⟩ := do_cmpR h0 hb o (r := 6) h1
    (split_code hc (show checkCode = checkCode.take 1 ++ [0x48, 0x39, 0xF0] ++ checkCode.drop 4 from rfl))
    (off 1 (by omega)) (by rfl) (by decide) r1 r6
  have hn : xs.length < two64 := by
    have : two64 = 18446744073709551616 := rfl
    omega
  have t2 : (step o (step o s)).flags.test 2 = some (Nat.blt k xs.length) := by
    rw [hf]
    show some (Nat.blt (k % two64) (xs.length % two64)) = _
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]
  obtain ⟨h3, _, k3⟩ := do_jcc h0 hb o (cc := 2) (rel := 2) h2
    (split_code hc (show checkCode = checkCode.take 4 ++ [0x72, 0x02] ++ checkCode.drop 6 from rfl))
    (off 4 (by omega)) (by rfl) rfl t2 (by (try simp only [List.length_cons, List.length_nil]); omega)
  cases hx : xs[k]? with
  | none =>
    show ∃ n, Traps code addr s0 (run o n s)
    have hge : xs.length ≤ k := List.getElem?_eq_none_iff.mp hx
    rw [show Nat.blt k xs.length = false from blt_false' hge] at h3
    simp only [Bool.cond_false] at h3
    exact ⟨4, do_ud2 h0 hb o h3
      (split_code hc (show checkCode = checkCode.take 6 ++ [0x0F, 0x0B] ++ checkCode.drop 8 from rfl))
      (off 6 (by omega))⟩
  | some x =>
    show x.toNat < two64 ∧
      ∃ n, Inv addr depth s0 (run o n s) (pre.length + getCode.length) (x.toNat :: stk)
    have hkl : k < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    rw [show Nat.blt k xs.length = true from Nat.blt_eq.mpr hkl] at h3
    simp only [Bool.cond_true] at h3
    have hx32 : x.toNat < 4294967296 := x.toNat_lt
    have htwo : two64 = 18446744073709551616 := rfl
    have hc2 : code = (pre ++ checkCode) ++ loadCode ++ post := by
      rw [hc]; simp only [List.append_assoc]
    have off2 : ∀ j, j ≤ 12 → (pre ++ checkCode ++ loadCode.take j).length = pre.length + 8 + j :=
      fun j hj => by
        rw [List.length_append, List.length_append, List.length_take]
        simp [checkCode, loadCode] <;> omega
    have r0 : (step o (step o (step o s))).reg 0 = k := by rw [k3, k2, r1]
    obtain ⟨h4, r4, _⟩ := do_add h0 hb o (r := 0) (x := k) (y := k) h3
      (split_code hc2 (show loadCode = loadCode.take 0 ++ [0x48, 0x01, 0xC0] ++ loadCode.drop 3 from rfl))
      (off2 0 (by omega)) (by rfl) (by decide) r0 r0 hk hk
    have r4' := r4.trans (show (k + k) % two64 = 2 * k by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    obtain ⟨h5, r5, _⟩ := do_add h0 hb o (r := 0) (x := 2 * k) (y := 2 * k) h4
      (split_code hc2 (show loadCode = loadCode.take 3 ++ [0x48, 0x01, 0xC0] ++ loadCode.drop 6 from rfl))
      (off2 3 (by omega)) (by rfl) (by decide) r4' r4' (by omega) (by omega)
    have r5' := r5.trans (show (2 * k + 2 * k) % two64 = 4 * k by
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have r7 := h5.frame 7 (by decide) (by decide) (by decide)
    obtain ⟨h6, r6', _⟩ := do_add h0 hb o (r := 7) (x := 4 * k) (y := s0.reg 7) h5
      (split_code hc2 (show loadCode = loadCode.take 6 ++ [0x48, 0x01, 0xF8] ++ loadCode.drop 9 from rfl))
      (off2 6 (by omega)) (by rfl) (by decide) r5' r7 (by omega) (by omega)
    have r6'' := r6'.trans (show (4 * k + s0.reg 7) % two64 = s0.reg 7 + 4 * k by
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
    obtain ⟨h7, r7'⟩ := do_load32 h0 hb o (a := s0.reg 7 + 4 * k) (v := x.toNat) h6
      (split_code hc2 (show loadCode = loadCode.take 9 ++ [0x8B, 0x00] ++ loadCode.drop 11 from rfl))
      (off2 9 (by omega)) (by rfl) (by decide) r6'' (by omega)
      (fun y y1 y2 => by rw [h6.perm]; exact (hacc y (by omega) (by omega)).1)
      (by
        rw [loadLE_congr _ s0.mem _ _ (fun y y1 y2 => h6.outside y (by
          rcases (hacc y (by omega) (by omega)).2 with g | g
          · exact Or.inl g
          · exact Or.inr (by omega)))]
        exact hdata k x hx) hx32
    have h8 := do_push h0 hb o (r := 0) (v := x.toNat) h7
      (split_code hc2 (show loadCode = loadCode.take 11 ++ [0x50] ++ loadCode.drop 12 from rfl))
      (off2 11 (by omega)) (by rfl) (by decide) r7' (by omega) (by omega)
    exact ⟨by omega, 8, h8⟩

/-- A unary node: the operand, then the operator's code, which pops it and pushes `f x` or
    traps. -/
theorem run_un {ca opc : List Nat} {sa : Nat} {ra : Option Nat} {P : List Nat → Prop}
    (f : Nat → Option Nat) (hra : Runs code addr depth s0 o ca sa P ra)
    (hop : ∀ (s : State) (x : Nat) (stk pre post : List Nat), code = pre ++ opc ++ post →
      Inv addr depth s0 s pre.length (x :: stk) → x < two64 →
      match f x with
      | some v => v < two64 ∧
          ∃ n, Inv addr depth s0 (run o n s) (pre.length + opc.length) (v :: stk)
      | none => ∃ n, Traps code addr s0 (run o n s)) :
    Runs code addr depth s0 o (ca ++ opc) (sa + 1) P
      (match (generalizing := false) ra with
        | some x => f x
        | none => none) := by
  intro pre post hcode s stk hP h hd
  have hca : code = pre ++ ca ++ (opc ++ post) := by
    rw [hcode]; simp only [List.append_assoc]
  have ha := hra pre _ hca s stk hP h (by omega)
  cases ra with
  | none => exact ha
  | some x =>
    obtain ⟨hx, ka, ha⟩ := ha
    have hco : code = (pre ++ ca) ++ opc ++ post := by
      rw [hca]; simp only [List.append_assoc]
    have hoa : (pre ++ ca).length = pre.length + ca.length := List.length_append
    have hun := hop _ x stk (pre ++ ca) post hco (hoa ▸ ha) hx
    have hlen : pre.length + (ca ++ opc).length = (pre ++ ca).length + opc.length := by
      simp only [List.length_append]; omega
    show match f x with
      | some v => v < two64 ∧ ∃ k, Inv addr depth s0 (run o k s) (pre.length + (ca ++ opc).length) (v :: stk)
      | none => ∃ k, Traps code addr s0 (run o k s)
    revert hun
    cases f x with
    | none => intro ⟨n, t⟩; exact ⟨ka + n, by rw [run_add]; exact t⟩
    | some v =>
      intro ⟨hv, n, t⟩
      exact ⟨hv, ka + n, by rw [run_add, hlen]; exact t⟩

include h0 hb in
/-- `op_guarded` for an operator of one operand. -/
theorem op_guarded1 {opc : List Nat} {f : Nat → Option Nat} (hc : opc.length < 32)
    (hop : ∀ (s : State) (x : Nat) (stk pre post : List Nat), code = pre ++ opc ++ post →
      Inv addr depth (withSkip s0 0) s pre.length (x :: stk) → x < two64 →
      match f x with
      | some v => v < two64 ∧
          ∃ n, Inv addr depth (withSkip s0 0) (run o n s) (pre.length + opc.length) (v :: stk)
      | none => ∃ n, Traps code addr (withSkip s0 0) (run o n s))
    (s : State) (x : Nat) (stk pre post : List Nat) (hcode : code = pre ++ guarded opc ++ post)
    (h : Inv addr depth (withSkip s0 0) s pre.length (x :: stk)) (hx : x < two64) :
    match f x with
    | some v => v < two64 ∧
        ∃ n, Inv addr depth (withSkip s0 0) (run o n s) (pre.length + (guarded opc).length) (v :: stk)
    | none => ∃ n, Traps code addr (withSkip s0 0) (run o n s) := by
  have h1 := run_guard h0 hb o h hcode (by decide) hc
  have hc1 : code = (pre ++ guardCode opc.length) ++ opc ++ post := by
    rw [hcode]; simp only [guarded, List.append_assoc]
  have hl1 : (pre ++ guardCode opc.length).length = pre.length + 5 := by
    rw [List.length_append]; rfl
  have h2 := hop (run o 2 s) x stk (pre ++ guardCode opc.length) post hc1 (hl1 ▸ h1) hx
  have e : pre.length + (guarded opc).length = (pre ++ guardCode opc.length).length + opc.length := by
    simp [guarded, guardCode]; omega
  revert h2
  cases f x with
  | none => intro ⟨n, t⟩; exact ⟨2 + n, by rw [run_add]; exact t⟩
  | some v =>
    intro ⟨hv, n, t⟩
    exact ⟨hv, 2 + n, by rw [run_add, e]; exact t⟩

include h0 hb in
/-- The code of an expression pushes its value or traps, on a stack of the shape it was encoded
    for, and does nothing while skipped. -/
theorem run_expr (hargs : ∀ a ∈ args, a < two64) {sh : List Bool} {e : Expr} {ta va : List Nat}
    (he : Encodes sh e ta va) (hwf : e.wf args.length) {xs : List UInt32}
    (hs : e.reads = true → SliceArg args xs depth s0) :
    (∀ env : List Nat, (∀ a ∈ env, a < two64) →
      Runs code addr depth (withSkip s0 0) o (exprCode sh e) e.size (Fits sh env) (e.eval args xs env)) ∧
      Skips code addr depth s0 o (exprCode sh e) e.size := by
  revert hwf hs
  induction he with
  | @const sh k =>
    intro hwf hs
    have hk : k < two64 := hwf
    refine ⟨fun env _ pre post hcode s stk _ h hd => ?_, fun d stk hd0 hd => ?_⟩
    · have g := run_guard h0 hb o h hcode (c := constCode k) (by decide) (show 11 < 32 by omega)
      have hc1 : code = (pre ++ guardCode 11) ++ constCode k ++ post := by
        rw [hcode]; simp only [exprCode, guarded, List.append_assoc]; rfl
      have h2 := run_const (atEntry_skip h0 0) hb o g hc1 (by rw [List.length_append]; rfl) hk
        (by simp only [Expr.size] at hd; omega)
      exact ⟨hk, 2 + 2, by rw [run_add]; exact h2⟩
    · exact skips_guarded h0 hb o (c := constCode k) (show 11 < 32 by omega) d stk hd0
        (by simp only [Expr.size] at hd; omega)
  | @param sh i =>
    intro hwf hs
    obtain ⟨hi, hi6⟩ : i < args.length ∧ i < 6 := hwf
    have hlen : (paramCode i).length < 32 := by
      match i, hi6 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
    refine ⟨fun env _ pre post hcode s stk _ h hd => ?_, fun d stk hd0 hd => ?_⟩
    · have hv : args[i]? = some args[i] := List.getElem?_eq_getElem hi
      show match args[i]? with
        | some v => v < two64 ∧ ∃ k, Inv addr depth (withSkip s0 0) (run o k s)
            (pre.length + (guarded (paramCode i)).length) (v :: stk)
        | none => ∃ k, Traps code addr (withSkip s0 0) (run o k s)
      rw [hv]
      have hvb : args[i] < two64 := hargs _ (List.getElem_mem hi)
      have g := run_guard h0 hb o h hcode (by decide) hlen
      have hc1 : code = (pre ++ guardCode (paramCode i).length) ++ paramCode i ++ post := by
        rw [hcode]; simp only [exprCode, guarded, List.append_assoc]
      have h2 := run_param (atEntry_skip h0 0) hb o g hc1 (by rw [List.length_append]; rfl) hi6 hv hvb
        (by simp only [Expr.size] at hd; omega)
      have e : pre.length + (guarded (paramCode i)).length = pre.length + 5 + (paramCode i).length := by
        simp [guarded, guardCode]; omega
      exact ⟨hvb, 2 + 1, by rw [run_add, e]; exact h2⟩
    · exact skips_guarded h0 hb o hlen d stk hd0 (by simp only [Expr.size] at hd; omega)
  | @var sh i k hk =>
    intro _ _
    have hc : exprCode sh (.var i) = guarded (varCode k) := by
      show guarded (varCode ((slotOf sh i).getD 0)) = _
      rw [hk]; rfl
    have hlen : (varCode k).length < 32 := show 26 < 32 by omega
    rw [hc]
    refine ⟨fun env henv pre post hcode s stk hP h hd => ?_, fun d stk hd0 hd => ?_⟩
    · obtain ⟨hget, hkl⟩ := slot_get sh i k stk hk hP.1
      rw [hP.2, List.getElem?_eq_getElem hkl] at hget
      have hvb : stk[k] < two64 := henv _ (List.mem_of_getElem? hget.symm)
      show match env[i]? with
        | some v => v < two64 ∧ ∃ n, Inv addr depth (withSkip s0 0) (run o n s)
            (pre.length + (guarded (varCode k)).length) (v :: stk)
        | none => ∃ n, Traps code addr (withSkip s0 0) (run o n s)
      rw [← hget]
      have g := run_guard h0 hb o h hcode (by decide) hlen
      have hc1 : code = (pre ++ guardCode (varCode k).length) ++ varCode k ++ post := by
        rw [hcode]; simp only [guarded, List.append_assoc]
      have h2 := run_var (atEntry_skip h0 0) hb o g hc1 (by rw [List.length_append]; rfl) hkl
        (List.getElem?_eq_getElem hkl) hvb (by simp only [Expr.size] at hd; omega)
      have e : pre.length + (guarded (varCode k)).length = pre.length + 5 + 26 := by
        show pre.length + (5 + 26) = pre.length + 5 + 26
        omega
      exact ⟨hvb, 2 + 7, by rw [run_add, e]; exact h2⟩
    · exact skips_guarded h0 hb o hlen d stk hd0 (by simp only [Expr.size] at hd; omega)
  | @add sh a b _ _ _ _ _ _ _ iha ihb =>
    intro hwf hs
    obtain ⟨wa, wb⟩ : a.wf args.length ∧ b.wf args.length := hwf
    obtain ⟨ra, sa⟩ := iha wa (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv => run_bin o (fun x y => bif Nat.blt (x + y) two64 then some (x + y) else none) (ra env henv) (rb env henv)
      (fun x _ h => h.push x)
      (op_guarded h0 hb o (opc := addCode) (show 11 < 32 by omega) (run_plus (atEntry_skip h0 0) hb o)),
      fun d stk hd0 hd => ?_⟩
    simp only [Expr.size] at hd
    exact ((sa d stk hd0 (by omega)).append (sb d stk hd0 (by omega))).append
      (skips_guarded h0 hb o (c := addCode) (show 11 < 32 by omega) d stk hd0 (by omega))
  | @wadd sh a b _ _ _ _ _ _ _ iha ihb =>
    intro hwf hs
    obtain ⟨wa, wb⟩ : a.wf args.length ∧ b.wf args.length := hwf
    obtain ⟨ra, sa⟩ := iha wa (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv => run_bin o (fun x y => some ((x + y) % two64)) (ra env henv) (rb env henv)
      (fun x _ h => h.push x)
      (op_guarded h0 hb o (opc := waddCode) (f := fun x y => some ((x + y) % two64)) (show 7 < 32 by omega)
        (run_wadd (atEntry_skip h0 0) hb o)),
      fun d stk hd0 hd => ?_⟩
    simp only [Expr.size] at hd
    exact ((sa d stk hd0 (by omega)).append (sb d stk hd0 (by omega))).append
      (skips_guarded h0 hb o (c := waddCode) (show 7 < 32 by omega) d stk hd0 (by omega))
  | @sub sh a b _ _ _ _ _ _ _ iha ihb =>
    intro hwf hs
    obtain ⟨wa, wb⟩ : a.wf args.length ∧ b.wf args.length := hwf
    obtain ⟨ra, sa⟩ := iha wa (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv => run_bin o (fun x y => bif Nat.ble y x then some (x - y) else none) (ra env henv) (rb env henv)
      (fun x _ h => h.push x)
      (op_guarded h0 hb o (opc := subCode) (show 11 < 32 by omega) (run_minus (atEntry_skip h0 0) hb o)),
      fun d stk hd0 hd => ?_⟩
    simp only [Expr.size] at hd
    exact ((sa d stk hd0 (by omega)).append (sb d stk hd0 (by omega))).append
      (skips_guarded h0 hb o (c := subCode) (show 11 < 32 by omega) d stk hd0 (by omega))
  | @cmp sh a b _ _ _ _ op _ _ iha ihb =>
    intro hwf hs
    obtain ⟨wa, wb⟩ : a.wf args.length ∧ b.wf args.length := hwf
    obtain ⟨ra, sa⟩ := iha wa (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv => run_bin o (fun x y => some (bif op.holds x y then 1 else 0))
      (ra env henv) (rb env henv) (fun x _ h => h.push x)
      (op_guarded h0 hb o (opc := setCode (setOp op.index))
        (f := fun x y => some (bif op.holds x y then 1 else 0)) (show 13 < 32 by omega)
        (run_cmp (atEntry_skip h0 0) hb o op)),
      fun d stk hd0 hd => ?_⟩
    simp only [Expr.size] at hd
    exact ((sa d stk hd0 (by omega)).append (sb d stk hd0 (by omega))).append
      (skips_guarded h0 hb o (c := setCode (setOp op.index)) (show 13 < 32 by omega) d stk hd0 (by omega))
  | @letE sh e body _ _ _ _ _ _ _ ihe ihb =>
    intro hwf hs
    obtain ⟨we, wb⟩ : e.wf args.length ∧ body.wf args.length := hwf
    obtain ⟨re, se⟩ := ihe we (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv => run_let o (rb := fun x => body.eval args xs (x :: env))
      (Q := fun x => Fits (true :: sh) (x :: env)) (re env henv)
      (fun x hx => rb (x :: env) (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact eval_lt args xs hargs e we env henv _ hx
        · exact henv a ha))
      (fun x _ h => h.bind x)
      (op_guarded h0 hb o (opc := secondCode) (f := fun _ y => some y) (show 4 < 32 by omega)
        (fun s x y stk pre post hcode h _ hy =>
          ⟨hy, run_second (atEntry_skip h0 0) hb o s x y stk pre post hcode h hy⟩)),
      fun d stk hd0 hd => ?_⟩
    simp only [Expr.size] at hd
    exact ((se d stk hd0 (by omega)).append (sb d stk hd0 (by omega))).append
      (skips_guarded h0 hb o (c := secondCode) (show 4 < 32 by omega) d stk hd0 (by omega))
  | @get sh i _ _ _ _ ihi =>
    intro hwf hs
    have S := hs rfl
    obtain ⟨ri, si⟩ := ihi hwf (fun _ => S)
    have e4 : (withSkip s0 0).reg 4 = s0.reg 4 := reg_setReg_ne _ _ _ _ (by decide)
    have e6 : (withSkip s0 0).reg 6 = s0.reg 6 := reg_setReg_ne _ _ _ _ (by decide)
    have e7 : (withSkip s0 0).reg 7 = s0.reg 7 := reg_setReg_ne _ _ _ _ (by decide)
    have hn : s0.reg 6 = xs.length := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp S.len
      exact (h0.arg 1 h1).trans h2
    have hacc : ∀ a, (withSkip s0 0).reg 7 ≤ a → a < (withSkip s0 0).reg 7 + 4 * xs.length →
        ((withSkip s0 0).mem.perm a).readable = true ∧
          (a < (withSkip s0 0).reg 4 - depth ∨ (withSkip s0 0).reg 4 + 8 ≤ a) := by
      rw [e7, e4]
      intro a h1 h2
      obtain ⟨hp, ho⟩ := S.access a h1 h2
      refine ⟨?_, ho⟩
      show (s0.mem.perm a).readable = true
      rcases hp with hp | hp <;> rw [hp] <;> rfl
    refine ⟨fun env henv => run_un o (fun k => (xs[k]?).map UInt32.toNat) (ri env henv)
      (op_guarded1 h0 hb o (opc := getCode) (show 20 < 32 by omega)
        (run_get (atEntry_skip h0 0) hb o (e6.trans hn) (by rw [e7]; exact S.fits)
          (by rw [e7]; exact S.data) hacc)),
      fun d stk hd0 hd => ?_⟩
    simp only [Expr.size] at hd
    exact (si d stk hd0 (by omega)).append
      (skips_guarded h0 hb o (c := getCode) (show 20 < 32 by omega) d stk hd0 (by omega))
  | @fold sh c i b _ _ _ _ _ _ _ _ _ _ _ _ _ ihc ihi ihb =>
    intro hwf hs
    obtain ⟨wc, wi, wb⟩ : c.wf args.length ∧ i.wf args.length ∧ b.wf args.length := hwf
    obtain ⟨rc, sc⟩ := ihc wc (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨ri, si⟩ := ihi wi (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv pre post hcode => ?_, fun d stk hd0 hd => ?_⟩
    · have hsize : c.size + i.size + b.size + 4 < two64 := by
        have h1 := size_le_code sh (.fold c i b)
        have h2 : (exprCode sh (.fold c i b)).length ≤ code.length := by
          rw [hcode]; simp only [List.length_append]; omega
        have h3 := h0.codeEnd
        simp only [Expr.size] at h1; omega
      refine runs_of (eval_lt args xs hargs (.fold c i b) ⟨wc, wi, wb⟩ env henv) (fun stk hP hd => ?_)
        pre post hcode
      simp only [Expr.size] at hd
      simp only [Expr.eval]
      have rc := rc env henv
      have ri := ri env henv
      cases hc : c.eval args xs env with
      | none =>
        rw [hc] at rc
        have f := (((rc.faults (stk := stk) hP (by omega)).append
          (exprCode (false :: sh) i)).append (guarded setupCode)).append
          (enterCode ++ nextCode ++ exprCode (false :: true :: true :: false :: sh) b ++ closeCode)
        cases i.eval args xs env <;> exact f
      | some n =>
        rw [hc] at rc
        have hn : n < two64 := eval_lt args xs hargs c wc env henv n hc
        have gc := rc.goes (stk := stk) hP (by omega)
        cases hi : i.eval args xs env with
        | none =>
          rw [hi] at ri
          exact (((gc.faults (ri.faults (stk := n :: stk) (hP.push n)
            (by simp only [List.length_cons]; omega))).append (guarded setupCode)).append
            (enterCode ++ nextCode ++ exprCode (false :: true :: true :: false :: sh) b ++ closeCode))
        | some a =>
          rw [hi] at ri
          have ha : a < two64 := eval_lt args xs hargs i wi env henv a hi
          have gi := (gc.append (ri.goes (stk := n :: stk) (hP.push n)
            (by simp only [List.length_cons]; omega))).append
            (goes_setup h0 hb o a n stk ha (by omega))
          have body : ∀ j acc, j < n → acc < two64 →
              Runs code addr depth (withSkip s0 0) o (exprCode (false :: true :: true :: false :: sh) b)
                b.size (Fits (false :: true :: true :: false :: sh) (acc :: j :: env))
                (b.eval args xs (acc :: j :: env)) :=
            fun j acc hj hacc => rb (acc :: j :: env) (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hacc
              · rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · exact henv x hx)
          have loop := goes_loop h0 hb o (stk := stk) (n := n) (a := a) body
            (fun j acc r => ⟨by have := hP.1; simp only [List.length_cons]; omega,
              congrArg (fun l => acc :: j :: l) hP.2⟩)
            sb (by omega) hn ha (by omega)
          show Outcome code addr depth s0 o (exprCode sh (.fold c i b)) stk
            (iter (fun j acc => b.eval args xs (acc :: j :: env)) n 0 a)
          cases hl : iter (fun j acc => b.eval args xs (acc :: j :: env)) n 0 a with
          | none =>
            rw [hl] at loop
            exact gi.faults loop
          | some v =>
            rw [hl] at loop
            exact gi.append loop
    · simp only [Expr.size] at hd
      have lsk : Goes code addr depth s0 o
          (enterCode ++ nextCode ++ exprCode (false :: true :: true :: false :: sh) b ++ closeCode)
          d stk d stk :=
        ((goes_enter_skip h0 hb o d hd0 (by omega) stk).append (sb (d + 1) stk (by omega) (by omega))).append
          (goes_close_skip h0 hb o (d + 1) (by omega) (by omega) stk)
      exact (((sc d stk hd0 (by omega)).append (si d stk hd0 (by omega))).append
        (skips_guarded h0 hb o (c := setupCode) (show setupCode.length < 32 by decide) d stk hd0
          (by omega))).append lsk
  | @ite sh c a b _ _ _ _ _ _ _ _ _ _ _ _ ihc iha ihb =>
    intro hwf hs
    obtain ⟨wc, wa, wb⟩ : c.wf args.length ∧ a.wf args.length ∧ b.wf args.length := hwf
    obtain ⟨rc, sc⟩ := ihc wc (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨ra, sa⟩ := iha wa (fun h => hs (by simp [Expr.reads, h]))
    obtain ⟨rb, sb⟩ := ihb wb (fun h => hs (by simp [Expr.reads, h]))
    refine ⟨fun env henv pre post hcode => ?_, fun d stk hd0 hd => ?_⟩
    · have hsz : c.size + a.size + b.size + 3 < two64 := by
        have h1 := size_le_code sh (.ite c a b)
        have h2 : (exprCode sh (.ite c a b)).length ≤ code.length := by
          rw [hcode]; simp only [List.length_append]; omega
        have h3 := h0.codeEnd
        simp only [Expr.size] at h1; omega
      refine runs_of (eval_lt args xs hargs (.ite c a b) ⟨wc, wa, wb⟩ env henv) (fun stk hP hd => ?_)
        pre post hcode
      simp only [Expr.size] at hd
      simp only [Expr.eval]
      have rc := rc env henv
      have ra := ra env henv
      have rb := rb env henv
      cases hc : c.eval args xs env with
      | none =>
        rw [hc] at rc
        exact ((((((rc.faults (stk := stk) hP (by omega)).append _).append _).append _).append _).append _)
      | some x =>
        rw [hc] at rc
        have gi := (rc.goes (stk := stk) hP (by omega)).append
          (goes_if h0 hb o x (eval_lt args xs hargs c wc env henv x hc) stk)
        cases hz : Nat.beq x 0
        · rw [hz] at gi
          dsimp only; rw [hz]
          show Outcome code addr depth s0 o (exprCode sh (.ite c a b)) stk (a.eval args xs env)
          cases ha : a.eval args xs env with
          | none =>
            rw [ha] at ra
            exact (((gi.faults (ra.faults (stk := stk) hP (by omega))).append _).append _).append _
          | some v =>
            rw [ha] at ra
            exact (((gi.append (ra.goes (stk := stk) hP (by omega))).append
              (goes_else h0 hb o 0 (by decide) _)).append
              (sb 1 (v :: stk) (by omega) (by omega))).append (goes_fi h0 hb o 1 (by decide) _)
        · rw [hz] at gi
          dsimp only; rw [hz]
          show Outcome code addr depth s0 o (exprCode sh (.ite c a b)) stk (b.eval args xs env)
          have g2 := (gi.append (sa 1 stk (by omega) (by omega))).append
            (goes_else h0 hb o 1 (by decide) _)
          cases hbv : b.eval args xs env with
          | none =>
            rw [hbv] at rb
            exact (g2.faults (rb.faults (stk := stk) hP (by omega))).append _
          | some v =>
            rw [hbv] at rb
            exact (g2.append (rb.goes (stk := stk) hP (by omega))).append (goes_fi h0 hb o 0 (by decide) _)
    · simp only [Expr.size] at hd
      have e : (bif Nat.beq (d + 1) 0 then 1 else bif Nat.beq (d + 1) 1 then 0 else d + 1) = d + 1 := by
        rw [beq_false (by omega : d + 1 ≠ 0), beq_false (by omega : d + 1 ≠ 1)]; rfl
      have ge : Goes code addr depth s0 o elseCode (d + 1) stk (d + 1) stk := by
        have g := goes_else h0 hb o (d + 1) (by omega) stk
        rwa [e] at g
      exact ((((sc d stk hd0 (by omega)).append (goes_if_skip h0 hb o d hd0 (by omega) stk)).append
        (sa (d + 1) stk (by omega) (by omega))).append ge).append
        (sb (d + 1) stk (by omega) (by omega)) |>.append (goes_fi h0 hb o (d + 1) (by omega) stk)

include h0 hb in
/-- `ret` with nothing pushed returns to the caller. -/
theorem do_ret {s : State} {off : Nat} (h : Inv addr depth s0 s off []) {pre post : List Nat}
    (hcode : code = pre ++ [0xC3] ++ post) (hoff : pre.length = off) :
    (step o s).status = .returned ∧ (step o s).rip = loadLE s0.mem (s0.reg 4) 8 ∧
      (step o s).reg 4 = s0.reg 4 + 8 ∧ (∀ r, r ≠ 4 → (step o s).reg r = s.reg r) ∧
      (step o s).trace = s.trace ∧ (step o s).mem = s.mem := by
  have hdec : decode [0xC3] = some (.ret, 1) := by rfl
  rw [step_at h0 hb o h hcode hoff hdec (by decide)]
  have hsp : s.reg 4 = s0.reg 4 := by have := h.sp; simp only [List.length_nil] at this; omega
  have htop := h0.top
  have hrd : ∀ x, s.reg 4 ≤ x → x < s.reg 4 + 8 → (s.mem.perm x).readable = true := by
    intro x h1 h2
    rw [h.perm, h0.stack x (by omega) (by omega)]; rfl
  have hc : checkAccess s.mem Perm.readable (s.reg 4) 8 = none :=
    checkAccess_none _ _ _ _ (by omega) hrd
  have hload : loadLE s.mem (s.reg 4) 8 = loadLE s0.mem (s0.reg 4) 8 := by
    rw [hsp]
    exact loadLE_congr _ _ _ _ (fun x h1 _ => h.outside x (Or.inr h1))
  have hslot : Nat.ble s.retSlot (s.reg 4) = true := by
    rw [h.slot, h0.slot, hsp]; exact Nat.ble_eq.mpr (Nat.le_refl _)
  have hret : ret s =
      { s.setReg 4 (s0.reg 4 + 8) with rip := loadLE s0.mem (s0.reg 4) 8, status := .returned } := by
    have hm : (s.reg 4 + 8) % two64 = s0.reg 4 + 8 := by rw [hsp]; exact Nat.mod_eq_of_lt htop
    unfold ret
    simp only [hc]
    rw [hload, hm]
    have hsl : (s.setReg 4 (s0.reg 4 + 8)).retSlot = s.retSlot := rfl
    simp only [hsl, hslot, Bool.cond_true]
    rfl
  have he : exec o .ret (addr + off + [0xC3].length) s =
      { s.setReg 4 (s0.reg 4 + 8) with rip := loadLE s0.mem (s0.reg 4) 8, status := .returned } := hret
  rw [he]
  have h4 : (4 : Nat) < s.regs.length := by rw [h.regs]; omega
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show (s.setReg 4 (s0.reg 4 + 8)).reg 4 = s0.reg 4 + 8
    exact reg_setReg_self _ _ _ h4
  · intro r hr
    show (s.setReg 4 (s0.reg 4 + 8)).reg r = s.reg r
    exact reg_setReg_ne _ _ _ _ hr

end Run

/-! ## The theorem -/

theorem guarded_lt (c : List Nat) (hl : c.length < 256) (h : ∀ b ∈ c, b < 256) :
    ∀ b ∈ guarded c, b < 256 := by
  intro b hb
  simp only [guarded, guardCode, List.cons_append, List.nil_append, List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | hb
  iterate 4 omega
  · exact hl
  · exact h b hb

theorem opCode_lt (t v : Nat) : ∀ b ∈ opCode t v, b < 256 := by
  match t with
  | 0 =>
    refine guarded_lt _ (show 11 < 256 by omega) (fun b hb => ?_)
    simp only [constCode, List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  | 1 =>
    match v with
    | 0 | 1 | 2 | 3 | 4 => exact guarded_lt _ (by decide) (by decide)
    | _ + 5 => exact guarded_lt _ (show 2 < 256 by omega) (show ∀ b ∈ [0x41, 0x51], b < 256 by decide)
  | 3 => exact guarded_lt _ (by decide) (by decide)
  | 4 =>
    match v with
    | 0 | 1 | 2 | 3 | 4 => exact guarded_lt _ (by decide) (by decide)
    | _ + 5 => exact guarded_lt _ (show 13 < 256 by omega) (show ∀ b ∈ setCode 0x95, b < 256 by decide)
  | 5 => exact (show ∀ b ∈ ifCode, b < 256 by decide)
  | 6 => exact (show ∀ b ∈ elseCode, b < 256 by decide)
  | 7 => exact (show ∀ b ∈ fiCode, b < 256 by decide)
  | 8 => exact guarded_lt _ (by decide) (by decide)
  | 10 => exact guarded_lt _ (by decide) (by decide)
  | 11 => exact (show ∀ b ∈ enterCode, b < 256 by decide)
  | 12 => exact (show ∀ b ∈ nextCode, b < 256 by decide)
  | 13 => exact (show ∀ b ∈ closeCode, b < 256 by decide)
  | 14 => exact guarded_lt _ (by decide) (by decide)
  | 9 =>
    refine guarded_lt _ (show 26 < 256 by omega) (fun b hb => ?_)
    simp only [varCode, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  | 15 => exact guarded_lt _ (by decide) (by decide)
  | 2 | _ + 16 => exact guarded_lt _ (by decide) (by decide)

theorem codeOf_lt (tags vals : List Nat) (n : Nat) : ∀ b ∈ codeOf tags vals n, b < 256 := by
  induction n with
  | zero => exact (show ∀ b ∈ prologue, b < 256 by decide)
  | succ n ih =>
    intro b hb
    rw [codeOf, List.mem_append] at hb
    rcases hb with hb | hb
    · exact ih b hb
    · exact opCode_lt _ _ b hb

/-- The prologue, the code of `e`, then `pop rax; ret` computes `e`. -/
theorem computes_expr (e : Expr) {ta va : List Nat} (he : Encodes [] e ta va) (args : List Nat)
    (xs : List UInt32) (hwf : e.wf args.length) (ha : ∀ a ∈ args, a < two64)
    (hb : ∀ b ∈ prologue ++ exprCode [] e ++ [0x58, 0xC3], b < 256) :
    Computes (prologue ++ exprCode [] e ++ [0x58, 0xC3]) args (8 * e.size)
      (fun s => e.reads = true → SliceArg args xs (8 * e.size) s) (e.eval args xs []) := by
  have key : ∀ (o : Oracle) (addr : Nat) (s : State),
      AtEntry (prologue ++ exprCode [] e ++ [0x58, 0xC3]) args addr (8 * e.size) s →
      (e.reads = true → SliceArg args xs (8 * e.size) s) →
      match e.eval args xs [] with
      | some v => ∃ k, Returns s (run o k s) (8 * e.size) v
      | none => ∃ k, Traps (prologue ++ exprCode [] e ++ [0x58, 0xC3]) addr s (run o k s) := by
    intro o addr s h0 hs
    have hinit : Inv addr (8 * e.size) s s 0 [] :=
      ⟨h0.running, h0.rip, h0.regs, rfl, Nat.zero_le _, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl,
        trivial, rfl, rfl⟩
    have hp := do_xorSkip h0 hb o hinit (pre := []) (post := exprCode [] e ++ [0x58, 0xC3])
      (by simp only [prologue, List.append_assoc, List.nil_append]) rfl
    have hr := (run_expr h0 hb o ha he hwf hs).1 [] (fun _ h => by cases h) prologue [0x58, 0xC3] rfl
      (step o s) [] ⟨Nat.le_refl _, rfl⟩ hp
      (by simp only [List.length_nil, Nat.zero_add]; exact Nat.le_refl _)
    have h4 : (withSkip s 0).reg 4 = s.reg 4 := reg_setReg_ne _ _ _ _ (by decide)
    revert hr
    cases e.eval args xs [] with
    | none =>
      intro ⟨k, hk⟩
      exact ⟨k + 1, hk.status, hk.rip, hk.trace⟩
    | some v =>
      intro ⟨_, k, hk⟩
      have h0' := atEntry_skip h0 0
      have hc1 : prologue ++ exprCode [] e ++ [0x58, 0xC3] =
          prologue ++ exprCode [] e ++ [0x58] ++ [0xC3] := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hdec : decode [0x58] = some (.pop 0, 1) := by rfl
      obtain ⟨h1, hrax, hkeep⟩ :=
        do_pop h0' hb o (r := 0) hk hc1 (by rw [List.length_append]) hdec (by decide) (Or.inl rfl)
      have hc2 : prologue ++ exprCode [] e ++ [0x58, 0xC3] =
          (prologue ++ exprCode [] e ++ [0x58]) ++ [0xC3] ++ [] := by
        rw [hc1, List.append_nil]
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ :=
        do_ret h0' hb o h1 hc2 (by rw [List.length_append, List.length_append])
      refine ⟨(k + 2) + 1, ?_⟩
      have hrun : run o ((k + 2) + 1) s = step o (step o (run o k (step o s))) := by
        show run o (k + 2) (step o s) = _
        rw [run_add]; rfl
      rw [hrun]
      rw [h4] at g2 g3
      refine ⟨g1, g2, ?_, g3, ?_, ?_, ?_⟩
      · rw [g4 0 (by decide)]; exact hrax
      · intro r hr
        have hr0 : r ≠ 0 ∧ r ≠ 4 ∧ r ≠ 10 ∧ r ≠ 11 := by
          simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          exact ⟨by omega, by omega, by omega, by omega⟩
        rw [g4 r hr0.2.1, hkeep r hr0.1 hr0.2.1, hk.frame r hr0.1 hr0.2.1 hr0.2.2.1]
        exact reg_setReg_ne _ _ _ _ hr0.2.2.2
      · rw [g5]; exact h1.trace
      · intro a haa
        rw [g6]; exact h1.outside a (by rw [h4]; exact haa)
  unfold Computes
  revert key
  cases e.eval args xs [] with
  | none => intro key o addr s h0 hs; exact key o addr s h0 hs
  | some v => intro key o addr s h0 hs; exact key o addr s h0 hs

theorem Correct.of_body (tags vals : List Nat) (n : Nat) (c c' : List Nat) (h : Body tags vals n c)
    (hn : n = len tags) (hc : c' = push (push c 0x58) 0xC3) : Correct c' tags vals := by
  have hc' : c' = codeOf tags vals tags.length ++ [0x58, 0xC3] := by
    rw [hc, h, hn, len_eq]
    simp only [push, List.append_assoc, List.cons_append, List.nil_append]
  have hbytes : ∀ b ∈ c', b < 256 := by
    intro b hb
    rw [hc', List.mem_append] at hb
    rcases hb with hb | hb
    · exact codeOf_lt _ _ _ b hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  refine ⟨hbytes, fun e args xs he hwf _ ha => ?_⟩
  obtain ⟨hlt, hlv, hz⟩ := encodes_length he
  have hcode : codeOf tags vals tags.length = prologue ++ exprCode [] e := by
    rw [zipCode_take tags vals (by rw [hlt, hlv]) _ (Nat.le_refl _), List.take_length,
      List.take_of_length_le (by rw [hlt, hlv]; exact Nat.le_refl _), hz]
  rw [hcode] at hc'
  rw [hc', hlt]
  exact computes_expr e he args xs hwf ha (hc' ▸ hbytes)

/-- For an expression that does not read the slice, `Correct` assumes nothing about one. -/
theorem Correct.without_slice {code tags vals : List Nat} (h : Correct code tags vals) (e : Expr)
    (args : List Nat) (he : Encodes [] e tags vals) (hr : e.reads = false) (hwf : e.wf args.length)
    (hn : args.length ≤ 6) (ha : ∀ a ∈ args, a < two64) :
    Computes code args (8 * tags.length) (fun _ => True) (e.eval args [] []) := by
  have h2 := h.2 e args [] he hwf hn ha
  revert h2
  cases e.eval args [] [] with
  | none => exact fun h2 o addr s h0 _ => h2 o addr s h0 (fun hc => by rw [hr] at hc; cases hc)
  | some v => exact fun h2 o addr s h0 _ => h2 o addr s h0 (fun hc => by rw [hr] at hc; cases hc)

/-! ## The statement is not vacuous -/

theorem slotOf_some (s : List Bool) : ∀ i, i < s.count true → ∃ k, slotOf s i = some k := by
  induction s with
  | nil => intro i h; cases h
  | cons b s ih =>
    intro i h
    cases b with
    | false =>
      obtain ⟨k, hk⟩ := ih i (by simpa using h)
      exact ⟨k + 1, by simp [slotOf, hk]⟩
    | true =>
      cases i with
      | zero => exact ⟨0, rfl⟩
      | succ i =>
        obtain ⟨k, hk⟩ := ih i (by simpa using h)
        exact ⟨k + 1, by simp [slotOf, hk]⟩

/-- Every variable of `e` names one of `n` enclosing `let`s or a `let` inside `e`. -/
def Expr.scoped : Nat → Expr → Prop
  | _, .const _ => True
  | _, .param _ => True
  | n, .add a b => a.scoped n ∧ b.scoped n
  | n, .sub a b => a.scoped n ∧ b.scoped n
  | n, .cmp _ a b => a.scoped n ∧ b.scoped n
  | n, .ite c a b => c.scoped n ∧ a.scoped n ∧ b.scoped n
  | n, .var i => i < n
  | n, .letE e body => e.scoped n ∧ body.scoped (n + 1)
  | n, .fold count init body => count.scoped n ∧ init.scoped n ∧ body.scoped (n + 2)
  | n, .get i => i.scoped n
  | n, .wadd a b => a.scoped n ∧ b.scoped n

/-- Every well-scoped expression is some program's. -/
theorem encodes_total (e : Expr) :
    ∀ s : List Bool, e.scoped (s.count true) → ∃ tags vals, Encodes s e tags vals := by
  induction e with
  | const k => intro s _; exact ⟨_, _, .const k⟩
  | param i => intro s _; exact ⟨_, _, .param i⟩
  | add a b iha ihb =>
    intro s h
    obtain ⟨_, _, ha⟩ := iha s h.1
    obtain ⟨_, _, hb⟩ := ihb (false :: s) (by simpa using h.2)
    exact ⟨_, _, .add 0 ha hb⟩
  | wadd a b iha ihb =>
    intro s h
    obtain ⟨_, _, ha⟩ := iha s h.1
    obtain ⟨_, _, hb⟩ := ihb (false :: s) (by simpa using h.2)
    exact ⟨_, _, .wadd 0 ha hb⟩
  | sub a b iha ihb =>
    intro s h
    obtain ⟨_, _, ha⟩ := iha s h.1
    obtain ⟨_, _, hb⟩ := ihb (false :: s) (by simpa using h.2)
    exact ⟨_, _, .sub 0 ha hb⟩
  | cmp op a b iha ihb =>
    intro s h
    obtain ⟨_, _, ha⟩ := iha s h.1
    obtain ⟨_, _, hb⟩ := ihb (false :: s) (by simpa using h.2)
    exact ⟨_, _, .cmp op ha hb⟩
  | ite c a b ihc iha ihb =>
    intro s h
    obtain ⟨_, _, hc⟩ := ihc s h.1
    obtain ⟨_, _, ha⟩ := iha s h.2.1
    obtain ⟨_, _, hb⟩ := ihb s h.2.2
    exact ⟨_, _, .ite 0 0 0 hc ha hb⟩
  | letE e b ihe ihb =>
    intro s h
    obtain ⟨_, _, he⟩ := ihe s h.1
    obtain ⟨_, _, hb⟩ := ihb (true :: s) (by simpa using h.2)
    exact ⟨_, _, .letE 0 he hb⟩
  | var i =>
    intro s h
    obtain ⟨k, hk⟩ := slotOf_some s i h
    exact ⟨_, _, .var hk⟩
  | fold c i b ihc ihi ihb =>
    intro s h
    obtain ⟨_, _, hc⟩ := ihc s h.1
    obtain ⟨_, _, hi⟩ := ihi (false :: s) (by simpa using h.2.1)
    obtain ⟨_, _, hb⟩ := ihb (false :: true :: true :: false :: s) (by simpa using h.2.2)
    exact ⟨_, _, .fold 0 0 0 0 hc hi hb⟩
  | get i ihi =>
    intro s h
    obtain ⟨_, _, hi⟩ := ihi s h
    exact ⟨_, _, .get 0 hi⟩

/-- Calls exist: the code at 4096, the stack below 2^40. -/
def entryState (code args : List Nat) (depth : Nat) : State :=
  let a := fun i => args.getD i 0
  { regs := [0, a 3, a 2, 0, 1099511627776, 0, a 1, a 0, a 4, a 5, 0, 0, 0, 0, 0, 0]
    flags := Flags.undef
    rip := 4096
    mem :=
      { val := fun x => code.getD (x - 4096) 0
        perm := fun x =>
          if 4096 ≤ x ∧ x < 4096 + code.length then .rx
          else if 1099511627776 - depth ≤ x ∧ x < 1099511627776 + 8 then .rw
          else .none }
    status := .running
    trace := []
    retSlot := 1099511627776 }

theorem atEntry_entryState (code args : List Nat) (depth : Nat) (hc : code.length ≤ 4294967296)
    (hd : depth ≤ 4294967296) (ha : args.length ≤ 6) :
    AtEntry code args 4096 depth (entryState code args depth) := by
  refine
    { running := rfl, rip := rfl, regs := rfl, codeByte := ?_, codeEnd := ?_, arg := ?_,
      room := ?_, top := ?_, stack := ?_, slot := rfl }
  · intro i hi
    refine ⟨?_, ?_⟩
    · show (if 4096 ≤ 4096 + i ∧ 4096 + i < 4096 + code.length then Perm.rx else _) = .rx
      rw [ite_eq_left (by exact ⟨by omega, by omega⟩)]
    · show code.getD (4096 + i - 4096) 0 = code[i]
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
  · show 4096 + code.length < 18446744073709551616
    omega
  · intro i hi
    have hi6 : i < 6 := by omega
    have hg : args.getD i 0 = args[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [← hg]
    match i, hi6 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  · show depth ≤ 1099511627776
    omega
  · show 1099511627776 + 8 < 18446744073709551616
    omega
  · intro x h1 h2
    have h1' : 1099511627776 - depth ≤ x := h1
    have h2' : x < 1099511627776 + 8 := h2
    show (if 4096 ≤ x ∧ x < 4096 + code.length then Perm.rx
      else if 1099511627776 - depth ≤ x ∧ x < 1099511627776 + 8 then Perm.rw else Perm.none) = .rw
    have hn : ¬ (4096 ≤ x ∧ x < 4096 + code.length) := fun h => by
      obtain ⟨_, h4⟩ := h
      omega
    rw [ite_eq_right hn, ite_eq_left (by exact ⟨h1', h2'⟩)]

/-- A call passing the slice `xs`: the code at 4096, the stack below 2^40, the elements at
    2^41. -/
def sliceState (code : List Nat) (xs : List UInt32) (depth : Nat) : State :=
  { entryState code [2199023255552, xs.length] depth with
    mem :=
      { val := fun x =>
          if x < 2199023255552 then code.getD (x - 4096) 0
          else (xs.getD ((x - 2199023255552) / 4) 0).toNat / 256 ^ ((x - 2199023255552) % 4) % 256
        perm := fun x =>
          if 2199023255552 ≤ x ∧ x < 2199023255552 + 4 * xs.length then .r
          else (entryState code [2199023255552, xs.length] depth).mem.perm x } }

theorem sliceArg_sliceState (code : List Nat) (xs : List UInt32) (depth : Nat)
    (hc : code.length ≤ 4294967296) (hd : depth ≤ 4294967296) (hx : xs.length ≤ 1099511627776) :
    AtEntry code [2199023255552, xs.length] 4096 depth (sliceState code xs depth) ∧
      SliceArg [2199023255552, xs.length] xs depth (sliceState code xs depth) := by
  have h := atEntry_entryState code [2199023255552, xs.length] depth hc hd (by simp)
  have e4 : (sliceState code xs depth).reg 4 = 1099511627776 := rfl
  have e7 : (sliceState code xs depth).reg 7 = 2199023255552 := rfl
  refine ⟨{ running := rfl, rip := rfl, regs := rfl, codeByte := ?_, codeEnd := h.codeEnd,
            arg := h.arg, room := h.room, top := h.top, stack := ?_, slot := rfl },
          { len := rfl, fits := ?_, data := ?_, access := ?_ }⟩
  · intro i hi
    obtain ⟨hp, hv⟩ := h.codeByte i hi
    have hlt : 4096 + i < 2199023255552 := by omega
    refine ⟨?_, ?_⟩
    · show (if 2199023255552 ≤ 4096 + i ∧ 4096 + i < 2199023255552 + 4 * xs.length then Perm.r
        else (entryState code [2199023255552, xs.length] depth).mem.perm (4096 + i)) = .rx
      rw [ite_eq_right (by omega)]; exact hp
    · show (if 4096 + i < 2199023255552 then code.getD (4096 + i - 4096) 0 else _) = code[i]
      rw [ite_eq_left hlt]; exact hv
  · intro a h1 h2
    rw [e4] at h1 h2
    show (if 2199023255552 ≤ a ∧ a < 2199023255552 + 4 * xs.length then Perm.r
      else (entryState code [2199023255552, xs.length] depth).mem.perm a) = .rw
    rw [ite_eq_right (by omega)]
    exact h.stack a h1 h2
  · rw [e7]
    show 2199023255552 + 4 * xs.length ≤ 18446744073709551616
    omega
  · intro i x hxi
    have hval : ∀ j, j < 4 → (sliceState code xs depth).mem.val (2199023255552 + 4 * i + j) =
        x.toNat / 256 ^ j % 256 := by
      intro j hj
      show (if 2199023255552 + 4 * i + j < 2199023255552 then _ else _) = _
      rw [ite_eq_right (by omega),
        show (2199023255552 + 4 * i + j - 2199023255552) / 4 = i by omega,
        show (2199023255552 + 4 * i + j - 2199023255552) % 4 = j by omega,
        List.getD_eq_getElem?_getD, hxi]
      rfl
    have h32 : x.toNat < 4294967296 := x.toNat_lt
    have h00 := hval 0 (by omega)
    rw [Nat.add_zero] at h00
    rw [e7]
    show (sliceState code xs depth).mem.val (2199023255552 + 4 * i) % 256 + 256 *
      ((sliceState code xs depth).mem.val (2199023255552 + 4 * i + 1) % 256 + 256 *
      ((sliceState code xs depth).mem.val (2199023255552 + 4 * i + 1 + 1) % 256 + 256 *
      ((sliceState code xs depth).mem.val (2199023255552 + 4 * i + 1 + 1 + 1) % 256 + 256 * 0))) =
      x.toNat
    rw [show 2199023255552 + 4 * i + 1 + 1 = 2199023255552 + 4 * i + 2 by omega,
      show 2199023255552 + 4 * i + 2 + 1 = 2199023255552 + 4 * i + 3 by omega,
      h00, hval 1 (by omega), hval 2 (by omega), hval 3 (by omega)]
    simp only [Nat.reducePow]
    omega
  · intro a h1 h2
    rw [e7] at h1 h2
    refine ⟨Or.inl ?_, Or.inr ?_⟩
    · show (if 2199023255552 ≤ a ∧ a < 2199023255552 + 4 * xs.length then Perm.r
        else (entryState code [2199023255552, xs.length] depth).mem.perm a) = .r
      rw [ite_eq_left ⟨h1, h2⟩]
    · rw [e4]; omega

/-- `Correct` can fail: a bare `ret` does not compute the constant 7. -/
theorem not_correct_ret : ¬ Correct [0xC3] [0] [7] := by
  intro ⟨_, h⟩
  have hc := h (.const 7) [] [] (.const 7) (show 7 < two64 by decide) (by decide) (by simp)
  have h0 := atEntry_entryState [0xC3] [] 8 (by decide) (by decide) (by decide)
  let o : Oracle := ⟨fun _ _ _ => 0, fun _ => 0⟩
  obtain ⟨k, hk⟩ := hc o 4096 (entryState [0xC3] [] 8) h0 (fun h => by cases h)
  have hinit : Inv 4096 8 (entryState [0xC3] [] 8) (entryState [0xC3] [] 8) 0 [] :=
    ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, trivial, rfl, rfl⟩
  obtain ⟨g1, _, _, g4, _⟩ :=
    do_ret h0 (by decide) o hinit (pre := []) (post := []) rfl rfl
  cases k with
  | zero =>
    have := hk.status
    cases this
  | succ k =>
    have hrun : run o (k + 1) (entryState [0xC3] [] 8) = step o (entryState [0xC3] [] 8) := by
      show run o k (step o (entryState [0xC3] [] 8)) = _
      exact run_stop o k _ (by rw [g1]; decide)
    rw [hrun] at hk
    have := hk.rax
    rw [g4 0 (by decide)] at this
    exact absurd this (show (0 : Nat) ≠ 7 by decide)

/-! ## `sum_u32_widened` -/

/-- The expression `SumProgram` encodes. -/
def sumExpr : Expr := .fold (.param 1) (.const 0) (.wadd (.var 0) (.get (.var 1)))

/-- `sumExpr` with the trapping `+` in place of `wrapping_add`. -/
def plusExpr : Expr := .fold (.param 1) (.const 0) (.add (.var 0) (.get (.var 1)))

theorem encodes_sumExpr :
    Encodes [] sumExpr [1, 0, 10, 11, 12, 9, 9, 14, 15, 13] [1, 0, 0, 0, 0, 1, 3, 0, 0, 0] :=
  .fold (tn := [1]) (vn := [1]) (ti := [0]) (vi := [0]) 0 0 0 0 (.param 1) (.const 0)
    (.wadd 0 (.var (i := 0) (k := 1) rfl) (.get 0 (.var (i := 1) (k := 3) rfl)))

theorem encodes_plusExpr :
    Encodes [] plusExpr [1, 0, 10, 11, 12, 9, 9, 14, 2, 13] [1, 0, 0, 0, 0, 1, 3, 0, 0, 0] :=
  .fold (tn := [1]) (vn := [1]) (ti := [0]) (vi := [0]) 0 0 0 0 (.param 1) (.const 0)
    (.add 0 (.var (i := 0) (k := 1) rfl) (.get 0 (.var (i := 1) (k := 3) rfl)))

/-- The rounds from index `i` take the sum of the first `i` elements to the sum of all. -/
theorem sum_rounds (args : List Nat) (xs : List UInt32) (env : List Nat) :
    ∀ k i, i + k = xs.length →
      iter (fun i acc => (Expr.wadd (.var 0) (.get (.var 1))).eval args xs (acc :: i :: env)) k i
        (SumSpec.sumPrefix xs i).toNat = some (SumSpec.sumPrefix xs xs.length).toNat := by
  intro k
  induction k with
  | zero => intro i h; rw [show i = xs.length by omega]; rfl
  | succ k ih =>
    intro i h
    have hi : i < xs.length := by omega
    have hx : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    have e : (Expr.wadd (.var 0) (.get (.var 1))).eval args xs
        ((SumSpec.sumPrefix xs i).toNat :: i :: env) = some (SumSpec.sumPrefix xs (i + 1)).toNat := by
      have h32 : (xs[i]).toNat < 4294967296 := (xs[i]).toNat_lt
      have h64 : (xs[i]).toNat < 2 ^ 64 := by omega
      simp only [Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, hx, Option.map_some,
        SumSpec.sumPrefix, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
    show (match (Expr.wadd (.var 0) (.get (.var 1))).eval args xs
        ((SumSpec.sumPrefix xs i).toNat :: i :: env) with
      | some v => iter _ k (i + 1) v
      | none => none) = _
    rw [e]
    exact ih (i + 1) (by omega)

/-- `M1`: a correct compilation of `sum_u32_widened` returns `SumSpec.sumList` of its slice. -/
theorem Correct.sums_u32 (code tags vals : List Nat) (h : Correct code tags vals)
    (hp : SumProgram tags vals) : SumsU32 code := by
  obtain ⟨rfl, rfl⟩ := hp
  intro o addr p xs s hp h0 hs
  have hlen : xs.length < two64 := by
    have h1 := hs.fits
    have h2 : two64 = 18446744073709551616 := rfl
    omega
  have hv : sumExpr.eval [p, xs.length] xs [] = some (SumSpec.sumList xs).toNat :=
    sum_rounds [p, xs.length] xs [] xs.length 0 (by omega)
  have c := h.2 sumExpr [p, xs.length] xs encodes_sumExpr
    ⟨⟨show 1 < 2 by omega, show 1 < 6 by omega⟩, show 0 < two64 by decide, trivial, trivial⟩
    (show 2 ≤ 6 by omega) (by simp [hp, hlen])
  rw [hv] at c
  exact c o addr s h0 (fun _ => hs)

theorem run_halted (o : Oracle) (n : Nat) (s : State) (h : s.status ≠ .running) : run o n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => show run o n (step o s) = s; rw [step_stop o s h]; exact ih

/-- A run stops in one state. -/
theorem run_stops (o : Oracle) (s : State) (k j : Nat) (hk : (run o k s).status ≠ .running)
    (hj : (run o j s).status ≠ .running) : run o k s = run o j s := by
  have key : ∀ a b, a ≤ b → (run o a s).status ≠ .running → run o b s = run o a s := by
    intro a b hab ha
    rw [show b = a + (b - a) by omega, run_add, run_halted o _ _ ha]
  rcases Nat.le_total k j with h | h
  · exact (key k j h hk).symm
  · exact key j k h hj

/-- A control: what that code returns is not the sum of another list, here the tail. -/
theorem not_sums_tail (o : Oracle) (code tags vals : List Nat) (h : Correct code tags vals)
    (hp : SumProgram tags vals) (hc : code.length ≤ 4294967296) :
    ¬ ∃ k, Returns (sliceState code [1] 80) (run o k (sliceState code [1] 80)) 80
      (SumSpec.sumList [1].tail).toNat := by
  rintro ⟨k, r⟩
  have ⟨ha, hs⟩ := sliceArg_sliceState code [1] 80 hc (by omega) (show 1 ≤ 1099511627776 by omega)
  obtain ⟨j, t⟩ := Correct.sums_u32 code tags vals h hp o 4096 _ [1] _ (by decide) ha hs
  have e := run_stops o _ k j (by rw [r.status]; decide) (by rw [t.status]; decide)
  have hrax := r.rax
  rw [e, t.rax] at hrax
  exact absurd hrax (by decide)

/-- Rounds of the trapping `+` over elements all `m` trap once the total passes 64 bits. -/
theorem plus_rounds (args : List Nat) (xs : List UInt32) (env : List Nat) (m : Nat)
    (hm : ∀ i, i < xs.length → xs[i]?.map (·.toNat) = some m) :
    ∀ k i acc, i + k = xs.length → acc < two64 → two64 ≤ acc + k * m →
      iter (fun i acc => (Expr.add (.var 0) (.get (.var 1))).eval args xs (acc :: i :: env)) k i acc
        = none := by
  intro k
  induction k with
  | zero => intro i acc _ h1 h2; omega
  | succ k ih =>
    intro i acc h h1 h2
    have e : (Expr.add (.var 0) (.get (.var 1))).eval args xs (acc :: i :: env)
        = bif Nat.blt (acc + m) two64 then some (acc + m) else none := by
      simp only [Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, hm i (by omega)]
    show (match (Expr.add (.var 0) (.get (.var 1))).eval args xs (acc :: i :: env) with
      | some v => iter _ k (i + 1) v
      | none => none) = none
    rw [e]
    cases hc : Nat.blt (acc + m) two64
    · rfl
    · rw [Nat.succ_mul] at h2
      exact ih (i + 1) (acc + m) (by omega) (Nat.blt_eq.mp hc) (by omega)

/-- A control: the same program with the trapping `+` does not return the sums, because it traps
    on a slice of `2^32 + 2` elements `2^32 - 1`. -/
theorem trapping_sum_not (o : Oracle) (code tags vals : List Nat) (h : Correct code tags vals)
    (ht : tags = [1, 0, 10, 11, 12, 9, 9, 14, 2, 13]) (hv : vals = [1, 0, 0, 0, 0, 1, 3, 0, 0, 0])
    (hc : code.length ≤ 4294967296) : ¬ SumsU32 code := by
  intro hsum
  subst ht hv
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = 4294967298 := ⟨_, rfl⟩
  have hlen : (List.replicate n (4294967295 : UInt32)).length = n := List.length_replicate
  have hm : ∀ i, i < (List.replicate n (4294967295 : UInt32)).length →
      (List.replicate n (4294967295 : UInt32))[i]?.map (·.toNat) = some 4294967295 := fun i hi => by
    rw [List.getElem?_replicate, ite_eq_left (by omega)]; rfl
  generalize List.replicate n (4294967295 : UInt32) = xs at hlen hm
  have h2 : two64 = 18446744073709551616 := rfl
  have ⟨ha, hs⟩ := sliceArg_sliceState code xs 80 hc (by omega) (show xs.length ≤ 1099511627776 by omega)
  have hx : xs.length < two64 := by omega
  obtain ⟨k, r⟩ := hsum o 4096 _ xs _ (by decide) ha hs
  have he : plusExpr.eval [2199023255552, xs.length] xs [] = none :=
    plus_rounds _ xs [] 4294967295 hm xs.length 0 0 (by omega) (by omega) (by omega)
  have c := h.2 plusExpr [2199023255552, xs.length] xs encodes_plusExpr
    ⟨⟨show 1 < 2 by omega, show 1 < 6 by omega⟩, show 0 < two64 by decide, trivial, trivial⟩
    (show 2 ≤ 6 by omega) (by simp [hx]; decide)
  rw [he] at c
  obtain ⟨j, t⟩ := c o 4096 _ ha (fun _ => hs)
  have e := run_stops o _ k j (by rw [r.status]; decide) (by rw [t.status]; decide)
  have hst := r.status
  rw [e, t.status] at hst
  cases hst

end X64.Cc
