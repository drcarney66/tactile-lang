/- Concrete certificates: hand-assembled code in the shape `machine/x64/emit.tl` produces
   (the x64 back end is not yet wired into `tlc`), and code the checker must refuse.  Bytes come
   from GNU as on `tools/x64model/examples/*.s`; the short sequences further down are written
   out with their instructions. -/
import machine.lean.X64.Check
import machine.lean.X64.KernelRfl
import machine.lean.X64.SumCode

namespace X64.Examples
open Pcb X64 X64.Chk

/-! ## `checked_add3(a, b, c: u32) = a + b + c`, trapping on overflow -/

def add3 (Wo : Pcb.Oracle) (X : Exts) : Fun (CoreD Wo X) where
  arity := 3
  blocks := .node .leaf 0
    { params := [0, 0, 0],
      body := [(.Op (tg (.Chk .Add .U .W32)) [.Param 0, .Param 1], [0]),
               (.Op (tg (.Chk .Add .U .W32)) [.Res 0, .Param 2], [0])],
      term := .Return [.Res 1] } .leaf
  entry := 0
  sites := .node .leaf 0 (pt 0 0) (.node .leaf 1 (pt 0 1) .leaf)
  spec := specOf [.Word .W32]

def add3Prog (Wo : Pcb.Oracle) (X : Exts) : Prog (CoreD Wo X) :=
  { funs := .node .leaf ⟨0⟩ (add3 Wo X) .leaf, externs := .leaf }

def add3Code : List Nat :=
  [85, 72, 137, 229, 83, 72, 131, 236, 8, 137, 251, 137, 216, 1, 240, 15, 130, 19, 0, 0, 0,
   137, 193, 1, 209, 15, 130, 16, 0, 0, 0, 137, 200, 72, 131, 196, 8, 91, 93, 195,
   191, 101, 0, 0, 0, 15, 11, 191, 101, 0, 0, 0, 15, 11]

def add3Cert : FunCert :=
  { blocks := [(0, { off := 11, locs := [3, 6, 2], shapes := [.w32, .w32, .w32] })],
    frame := 24, saved := [(5, 8), (3, 16)], rbpFrame := true, ret := .w32 }

def add3Traps : List (Nat × TrapCode) := [(45, ⟨.Overflow, ⟨0⟩, 0⟩), (52, ⟨.Overflow, ⟨0⟩, 1⟩)]

def add3Ctx : Ctx := { code := add3Code, len := 54, fc := add3Cert, traps := add3Traps }

/-! ## `absdiff(a, b: u64) = if a < b then b - a else a - b` -/

def absdiff (Wo : Pcb.Oracle) (X : Exts) : Fun (CoreD Wo X) where
  arity := 2
  blocks := .node
    (.node .leaf 0
      { params := [1, 1],
        body := [(.Op (tg (.Cmp .Lt .U .W64)) [.Param 0, .Param 1], [2])],
        term := .Branch (.Res 0) ⟨1, [.Param 0, .Param 1]⟩ ⟨2, [.Param 0, .Param 1]⟩ } .leaf)
    1
    { params := [1, 1],
      body := [(.Op (tg (.Wrap .Sub .W64 (.ArithWrap .Sub .U .W64))) [.Param 1, .Param 0], [1])],
      term := .Return [.Res 0] }
    (.node .leaf 2
      { params := [1, 1],
        body := [(.Op (tg (.Wrap .Sub .W64 (.ArithWrap .Sub .U .W64))) [.Param 0, .Param 1], [1])],
        term := .Return [.Res 0] } .leaf)
  entry := 0
  sites := .leaf
  spec := specOf [.Word .W32, .Word .W64, .Bool]

def absdiffProg (Wo : Pcb.Oracle) (X : Exts) : Prog (CoreD Wo X) :=
  { funs := .node .leaf ⟨0⟩ (absdiff Wo X) .leaf, externs := .leaf }

def absdiffCode : List Nat :=
  [72, 57, 247, 15, 146, 192, 15, 182, 192, 72, 133, 192, 15, 133, 5, 0, 0, 0, 233, 7, 0, 0, 0,
   72, 137, 240, 72, 41, 248, 195, 72, 137, 248, 72, 41, 240, 195]

def absBlock (off : Nat) : BlockCert := { off := off, locs := [7, 6], shapes := [.w64, .w64] }

def absdiffCert : FunCert :=
  { blocks := [(0, absBlock 0), (1, absBlock 23), (2, absBlock 30)],
    frame := 0, saved := [], rbpFrame := false, ret := .w64 }

def absdiffCtx : Ctx := { code := absdiffCode, len := 37, fc := absdiffCert, traps := [] }

/-! ## Acceptance -/

theorem add3_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ add3Ctx = true := by kernel_rfl

theorem absdiff_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (absdiffProg Wo X) ⟨0⟩ absdiffCtx = true := by kernel_rfl

/-! ## Rejection: each change to the bytes or the certificate is refused -/

def add3With (code : List Nat) : Ctx := { add3Ctx with code := code }

/-- `jc` turned into `jae` (one flipped bit, wrong condition code). -/
theorem add3_condition (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 16 131)) = false := by
  kernel_rfl

/-- The `jc` lands one byte late. -/
theorem add3_target (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 17 20)) = false := by
  kernel_rfl

/-- The two trap sites exchanged in the certificate. -/
theorem add3_sites (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩
      { add3Ctx with traps := [(45, ⟨.Overflow, ⟨0⟩, 1⟩), (52, ⟨.Overflow, ⟨0⟩, 0⟩)] } = false := by
  kernel_rfl

/-- The first overflow check replaced by six `nop`s. -/
theorem add3_unchecked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩
      (add3With (((((( add3Code.set 15 144).set 16 144).set 17 144).set 18 144).set 19 144).set 20 144))
      = false := by
  kernel_rfl

/-- `add eax, esi` turned into `add eax, edx` (swapped register). -/
theorem add3_register (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 14 208)) = false := by
  kernel_rfl

/-- The frame is one byte larger than the certificate says. -/
theorem add3_frame (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 8 9)) = false := by
  kernel_rfl

def absdiffWith (code : List Nat) : Ctx := { absdiffCtx with code := code }

/-- `jne` turned into `je`. -/
theorem absdiff_condition (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (absdiffProg Wo X) ⟨0⟩ (absdiffWith (absdiffCode.set 13 132)) = false := by
  kernel_rfl

/-- The relocations of the two branch targets exchanged. -/
theorem absdiff_relocations (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (absdiffProg Wo X) ⟨0⟩
      (absdiffWith ((absdiffCode.set 14 12).set 19 0)) = false := by
  kernel_rfl

/-- `setb` turned into `setbe`. -/
theorem absdiff_setcc (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (absdiffProg Wo X) ⟨0⟩ (absdiffWith (absdiffCode.set 4 150)) = false := by
  kernel_rfl

/-- `cmp rdi, rsi` turned into `cmp rsi, rdi`. -/
theorem absdiff_operands (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (absdiffProg Wo X) ⟨0⟩ (absdiffWith (absdiffCode.set 2 254)) = false := by
  kernel_rfl

/-- The certificate puts block 1 where block 2's code is and vice versa. -/
theorem absdiff_blocks (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (absdiffProg Wo X) ⟨0⟩
      { absdiffCtx with fc := { absdiffCert with
          blocks := [(0, absBlock 0), (1, absBlock 30), (2, absBlock 23)] } } = false := by
  kernel_rfl

/-! ## The shape-v1 sum (`SumCode.lean`) -/

theorem sum_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ sumCtx = true := by kernel_rfl

def sumWith (code : List Nat) : Ctx := { sumCtx with code := code }

/-- `jae` turned into `ja`: index `len` would pass the bounds check. -/
theorem sum_above (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 204 135)) = false := by
  kernel_rfl

/-- Element stride 8 instead of 4. -/
theorem sum_scale (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 211 8)) = false := by
  kernel_rfl

/-- The bounds check's `jae` lands on the overflow trap. -/
theorem sum_trap_target (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 205 160)) = false := by
  kernel_rfl

/-- The loop's `je` falls into the body's move stub on both outcomes. -/
theorem sum_branch_target (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 114 0)) = false := by
  kernel_rfl

/-- The back edge enters the loop body instead of the loop header. -/
theorem sum_back_edge (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 316 104)) = false := by
  kernel_rfl

/-! The next two have one more instruction than `sumCode`, a second load of `i`, so block 3
    and the trap stubs move by four bytes. -/

/-- `asm.sh sum --defsym HOISTED=1`: the element is loaded before its bounds check. -/
def sumHoisted : List Nat :=
  [85, 72, 137, 229, 72, 129, 236, 192, 0, 0, 0, 72, 137, 125, 240, 72, 137, 117, 248, 72, 139,
   69, 248, 72, 137, 69, 232, 72, 139, 125, 240, 72, 139, 117, 248, 72, 186, 0, 0, 0, 0, 0, 0, 0,
   0, 72, 185, 0, 0, 0, 0, 0, 0, 0, 0, 76, 139, 69, 232, 233, 0, 0, 0, 0, 72, 137, 125, 216, 72,
   137, 117, 224, 72, 137, 85, 208, 72, 137, 77, 200, 76, 137, 69, 192, 72, 139, 69, 208, 72, 139,
   77, 192, 72, 57, 200, 15, 146, 192, 15, 182, 192, 72, 137, 69, 184, 72, 139, 69, 184, 72, 133,
   192, 15, 132, 25, 0, 0, 0, 72, 139, 125, 216, 72, 139, 117, 224, 72, 139, 85, 208, 72, 139, 77,
   200, 76, 139, 69, 192, 233, 25, 0, 0, 0, 72, 139, 125, 216, 72, 139, 117, 224, 72, 139, 85,
   208, 72, 139, 77, 200, 76, 139, 69, 192, 233, 156, 0, 0, 0, 72, 137, 125, 168, 72, 137, 117,
   176, 72, 137, 85, 160, 72, 137, 77, 152, 76, 137, 69, 144, 76, 139, 69, 168, 76, 139, 77, 176,
   72, 139, 85, 160, 72, 184, 4, 0, 0, 0, 0, 0, 0, 0, 72, 15, 175, 208, 73, 1, 208, 65, 139, 0,
   72, 139, 85, 160, 76, 57, 202, 15, 131, 138, 0, 0, 0, 72, 137, 69, 136, 72, 139, 69, 136, 72,
   137, 69, 128, 72, 139, 69, 152, 72, 139, 77, 128, 72, 1, 200, 72, 137, 133, 120, 255, 255, 255,
   72, 139, 69, 160, 72, 185, 1, 0, 0, 0, 0, 0, 0, 0, 72, 1, 200, 15, 130, 87, 0, 0, 0, 72, 137,
   133, 112, 255, 255, 255, 72, 139, 125, 168, 72, 139, 117, 176, 72, 139, 149, 112, 255, 255,
   255, 72, 139, 141, 120, 255, 255, 255, 76, 139, 69, 144, 233, 252, 254, 255, 255, 72, 137, 189,
   96, 255, 255, 255, 72, 137, 181, 104, 255, 255, 255, 72, 137, 149, 88, 255, 255, 255, 72, 137,
   141, 80, 255, 255, 255, 76, 137, 133, 72, 255, 255, 255, 72, 139, 133, 80, 255, 255, 255, 72,
   137, 236, 93, 195, 15, 11, 15, 11]

/-- `asm.sh sum --defsym RELOAD=1`: the same instructions with the load after the check. -/
def sumReload : List Nat :=
  [85, 72, 137, 229, 72, 129, 236, 192, 0, 0, 0, 72, 137, 125, 240, 72, 137, 117, 248, 72, 139,
   69, 248, 72, 137, 69, 232, 72, 139, 125, 240, 72, 139, 117, 248, 72, 186, 0, 0, 0, 0, 0, 0, 0,
   0, 72, 185, 0, 0, 0, 0, 0, 0, 0, 0, 76, 139, 69, 232, 233, 0, 0, 0, 0, 72, 137, 125, 216, 72,
   137, 117, 224, 72, 137, 85, 208, 72, 137, 77, 200, 76, 137, 69, 192, 72, 139, 69, 208, 72, 139,
   77, 192, 72, 57, 200, 15, 146, 192, 15, 182, 192, 72, 137, 69, 184, 72, 139, 69, 184, 72, 133,
   192, 15, 132, 25, 0, 0, 0, 72, 139, 125, 216, 72, 139, 117, 224, 72, 139, 85, 208, 72, 139, 77,
   200, 76, 139, 69, 192, 233, 25, 0, 0, 0, 72, 139, 125, 216, 72, 139, 117, 224, 72, 139, 85,
   208, 72, 139, 77, 200, 76, 139, 69, 192, 233, 156, 0, 0, 0, 72, 137, 125, 168, 72, 137, 117,
   176, 72, 137, 85, 160, 72, 137, 77, 152, 76, 137, 69, 144, 76, 139, 69, 168, 76, 139, 77, 176,
   72, 139, 85, 160, 76, 57, 202, 15, 131, 162, 0, 0, 0, 72, 139, 85, 160, 72, 184, 4, 0, 0, 0, 0,
   0, 0, 0, 72, 15, 175, 208, 73, 1, 208, 65, 139, 0, 72, 137, 69, 136, 72, 139, 69, 136, 72, 137,
   69, 128, 72, 139, 69, 152, 72, 139, 77, 128, 72, 1, 200, 72, 137, 133, 120, 255, 255, 255, 72,
   139, 69, 160, 72, 185, 1, 0, 0, 0, 0, 0, 0, 0, 72, 1, 200, 15, 130, 87, 0, 0, 0, 72, 137, 133,
   112, 255, 255, 255, 72, 139, 125, 168, 72, 139, 117, 176, 72, 139, 149, 112, 255, 255, 255, 72,
   139, 141, 120, 255, 255, 255, 76, 139, 69, 144, 233, 252, 254, 255, 255, 72, 137, 189, 96, 255,
   255, 255, 72, 137, 181, 104, 255, 255, 255, 72, 137, 149, 88, 255, 255, 255, 72, 137, 141, 80,
   255, 255, 255, 76, 137, 133, 72, 255, 255, 255, 72, 139, 133, 80, 255, 255, 255, 72, 137, 236,
   93, 195, 15, 11, 15, 11]

def sumMoved (code : List Nat) : Ctx :=
  { code := code, len := 375,
    fc := { sumCert with
      blocks := [(0, { off := 11, locs := [7, 6], shapes := [.slice] }),
        (1, { off := 64, locs := sumLocs, shapes := [.slice, .w64, .w64, .w64] }),
        (2, { off := 168, locs := sumLocs, shapes := [.slice, .w64, .w64, .w64] }),
        (3, { off := 324, locs := sumLocs, shapes := [.unit, .slice, .w64, .w64, .w64] })] },
    traps := [(371, ⟨.Bounds, ⟨0⟩, 0⟩), (373, ⟨.Overflow, ⟨0⟩, 1⟩)] }

theorem sum_reload_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumMoved sumReload) = true := by kernel_rfl

/-- A load hoisted above its bounds check is refused. -/
theorem sum_hoisted (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumMoved sumHoisted) = false := by kernel_rfl

/-! ## The parameters' shapes come from their declared types, not from the certificate -/

/-- `fn(x: T) -> T { x }`. -/
def ident (Wo : Pcb.Oracle) (X : Exts) (t : TyShape) : Fun (CoreD Wo X) where
  arity := 1
  blocks := .node .leaf 0 { params := [0], body := [], term := .Return [.Param 0] } .leaf
  entry := 0
  sites := .leaf
  spec := specOf [t]

def identProg (Wo : Pcb.Oracle) (X : Exts) (t : TyShape) : Prog (CoreD Wo X) :=
  { funs := .node .leaf ⟨0⟩ (ident Wo X t) .leaf, externs := .leaf }

/-- Certifies the parameter and the result as `sh`. -/
def identCtx (code : List Nat) (sh : Shape) : Ctx :=
  { code := code, len := code.length,
    fc := { blocks := [(0, ⟨0, [7], [sh]⟩)], frame := 0, saved := [], rbpFrame := false, ret := sh },
    traps := [] }

/-- `mov rax, rdi; ret` -/
def move64 : List Nat := [72, 137, 248, 195]
/-- `mov eax, edi; ret` -/
def move32 : List Nat := [137, 248, 195]

theorem ident_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩ (identCtx move64 .w64) = true := by
  kernel_rfl

theorem ident32_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W32)) ⟨0⟩ (identCtx move32 .w32) = true := by
  kernel_rfl

/-- The truncating `mov` for a `u64`. -/
theorem ident_truncated (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩ (identCtx move32 .w64) = false := by
  kernel_rfl

/-- The same with a certificate that calls the `u64` parameter a `u32`. -/
theorem ident_narrowed (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩ (identCtx move32 .w32) = false := by
  kernel_rfl

/-- `fn(xs: &[T]) -> T { xs[0] }`. -/
def head (Wo : Pcb.Oracle) (X : Exts) (w : Pcb.W) : Fun (CoreD Wo X) where
  arity := 1
  blocks := .node .leaf 0
    { params := [0], body := [(.Op (tg .Index) [.Param 0, .Lit (.Word .W64 0)], [1])],
      term := .Return [.Res 0] } .leaf
  entry := 0
  sites := .node .leaf 0 (pt 0 0) .leaf
  spec := specOf [.Slice 1, .Word w]

def headProg (Wo : Pcb.Oracle) (X : Exts) (w : Pcb.W) : Prog (CoreD Wo X) :=
  { funs := .node .leaf ⟨0⟩ (head Wo X w) .leaf, externs := .leaf }

/-- `movabs rax, 0; cmp rax, rsi; jae trap; movabs rcx, 4; imul rax, rcx; add rdi, rax;
    mov eax, [rdi]; ret; trap: ud2` -/
def headCode : List Nat :=
  [72, 184, 0, 0, 0, 0, 0, 0, 0, 0, 72, 57, 240, 15, 131, 20, 0, 0, 0,
   72, 185, 4, 0, 0, 0, 0, 0, 0, 0, 72, 15, 175, 193, 72, 1, 199, 139, 7, 195, 15, 11]

def headCtx : Ctx :=
  { code := headCode, len := 41,
    fc := { blocks := [(0, ⟨0, [7, 6], [.slice]⟩)], frame := 0, saved := [], rbpFrame := false,
            ret := .w32 },
    traps := [(39, ⟨.Bounds, ⟨0⟩, 0⟩)] }

theorem head_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (headProg Wo X .W32) ⟨0⟩ headCtx = true := by kernel_rfl

/-- A 32-bit load from a `&[u64]`: the only regions are of 32-bit words. -/
theorem head_wide (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (headProg Wo X .W64) ⟨0⟩ headCtx = false := by kernel_rfl

/-! ## The frame is at most `maxFrame` -/

/-- `sub rsp, 4104; mov rax, rdi; add rsp, 4104; ret` -/
def frame4104 : List Nat :=
  [72, 129, 236, 8, 16, 0, 0, 72, 137, 248, 72, 129, 196, 8, 16, 0, 0, 195]
/-- The same with a frame of 4112 bytes. -/
def frame4112 : List Nat :=
  [72, 129, 236, 16, 16, 0, 0, 72, 137, 248, 72, 129, 196, 16, 16, 0, 0, 195]

def framedCtx (code : List Nat) (frame : Nat) : Ctx :=
  { code := code, len := 18,
    fc := { blocks := [(0, ⟨7, [7], [.w64]⟩)], frame, saved := [], rbpFrame := false, ret := .w64 },
    traps := [] }

theorem frame_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩ (framedCtx frame4104 4104) = true := by
  kernel_rfl

theorem frame_too_large (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩ (framedCtx frame4112 4112) = false := by
  kernel_rfl

/-! ## `rsp` stays a stack address and nothing below it is used

The machine model has no signals, but a signal handler on hardware runs below `rsp`: a
function that points `rsp` into its slice loses elements to it. -/

/-- A `u64` identity with a frame: `push rbp; mov rbp, rsp; <body>; pop rbp; ret`. -/
def framedIdent (body : List Nat) : Ctx :=
  { code := [85, 72, 137, 229] ++ body ++ [93, 195], len := body.length + 6,
    fc := { blocks := [(0, ⟨4, [7], [.w64]⟩)], frame := 8, saved := [(5, 8)], rbpFrame := true,
            ret := .w64 },
    traps := [] }

/-- `mov rsp, rbp; mov rax, rdi` -/
theorem rsp_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (framedIdent [72, 137, 236, 72, 137, 248]) = true := by kernel_rfl

/-- `mov rsp, rdi; mov rax, rdi; mov rsp, rbp` -/
theorem rsp_moved (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (framedIdent [72, 137, 252, 72, 137, 248, 72, 137, 236]) = false := by kernel_rfl

/-- `push rbp; mov rbp, rsp; sub rsp, 16; <body>; pop rbp; ret` -/
def slotIdent (body : List Nat) : Ctx :=
  { code := [85, 72, 137, 229, 72, 131, 236, 16] ++ body ++ [93, 195], len := body.length + 10,
    fc := { blocks := [(0, ⟨8, [7], [.w64]⟩)], frame := 24, saved := [(5, 8)], rbpFrame := true,
            ret := .w64 },
    traps := [] }

/-- `mov [rbp-16], rdi; mov rax, [rbp-16]; mov rsp, rbp` -/
theorem slot_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (slotIdent [72, 137, 125, 240, 72, 139, 69, 240, 72, 137, 236]) = true := by kernel_rfl

/-- The slot is read after `rsp` has moved above it. -/
theorem slot_below_rsp (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (slotIdent [72, 137, 125, 240, 72, 137, 236, 72, 139, 69, 240]) = false := by kernel_rfl

/-- `mov rsp, rbp; sub rsp, 16` between the store and the load: a signal in between
    would have overwritten the slot. -/
theorem slot_moved_back (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (slotIdent [72, 137, 125, 240, 72, 137, 236, 72, 131, 236, 16, 72, 139, 69, 240, 72, 137, 236])
      = false := by kernel_rfl

/-- `head` with `mov r32, 0` before the `ud2`: `eax` (`0xb8`) or `esp` (`0xbc`). -/
def stubCtx (op : Nat) : Ctx :=
  { headCtx with
    code := headCode.take 39 ++ [op, 0, 0, 0, 0, 15, 11], len := 46,
    traps := [(44, ⟨.Bounds, ⟨0⟩, 0⟩)] }

theorem stub_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (headProg Wo X .W32) ⟨0⟩ (stubCtx 184) = true := by kernel_rfl

/-- The trap would be delivered with `rsp = 0`. -/
theorem stub_rsp (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (headProg Wo X .W32) ⟨0⟩ (stubCtx 188) = false := by kernel_rfl

/-! ## Wrong programs, by kind of fault -/

/-- The accumulator starts at 1: the wrong sum. -/
theorem sum_wrong_start (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 47 1)) = false := by
  kernel_rfl

/-- `add rax, rcx` turned into `sub rax, rcx`: the wrong sum. -/
theorem sum_subtracts (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 250 41)) = false := by
  kernel_rfl

/-- The index advances by 0: the loop never ends. -/
theorem sum_stuck_index (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (sumProg Wo X) ⟨0⟩ (sumWith (sumCode.set 265 0)) = false := by
  kernel_rfl

/-- `pop rbx` turned into `pop rcx`: a callee-saved register is left clobbered. -/
theorem add3_clobber (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 37 89)) = false := by
  kernel_rfl

/-- `pop rbp` turned into `nop`: `ret` would pop the saved `rbp`. -/
theorem add3_unbalanced (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 38 144)) = false := by
  kernel_rfl

/-- `add rsp, 8` turned into `add rsp, 0`: the pops read the wrong slots. -/
theorem add3_short_release (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (add3Prog Wo X) ⟨0⟩ (add3With (add3Code.set 36 0)) = false := by
  kernel_rfl

/-- `mov [rbp+8], rdi; mov rax, rdi; mov rsp, rbp`: overwrites the return address. -/
theorem store_return_address (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (slotIdent [72, 137, 125, 8, 72, 137, 248, 72, 137, 236]) = false := by kernel_rfl

/-- `mov [rbp+16], rdi; …`: writes into the caller's frame. -/
theorem store_caller_frame (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (slotIdent [72, 137, 125, 16, 72, 137, 248, 72, 137, 236]) = false := by kernel_rfl

/-- `mov [rdi], rdi; …`: writes wherever the argument points, code and the caller's memory
    included. -/
theorem store_through_pointer (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (identProg Wo X (.Word .W64)) ⟨0⟩
      (slotIdent [72, 137, 63, 72, 137, 248, 72, 137, 236]) = false := by kernel_rfl

/-- `fn(x: u64) -> u64 { x }` in two blocks: `b0(x): jump b1(x)`, `b1(x): return x`. -/
def two (Wo : Pcb.Oracle) (X : Exts) : Fun (CoreD Wo X) where
  arity := 1
  blocks := .node .leaf 0 { params := [0], body := [], term := .Jump ⟨1, [.Param 0]⟩ }
    (.node .leaf 1 { params := [0], body := [], term := .Return [.Param 0] } .leaf)
  entry := 0
  sites := .leaf
  spec := specOf [.Word .W64]

def twoProg (Wo : Pcb.Oracle) (X : Exts) : Prog (CoreD Wo X) :=
  { funs := .node .leaf ⟨0⟩ (two Wo X) .leaf, externs := .leaf }

/-- Block 1 at offset `off1` of `code`. -/
def twoCtx (code : List Nat) (off1 : Nat) : Ctx :=
  { code := code, len := code.length,
    fc := { blocks := [(0, ⟨0, [7], [.w64]⟩), (1, ⟨off1, [7], [.w64]⟩)], frame := 0, saved := [],
            rbpFrame := false, ret := .w64 },
    traps := [] }

/-- `jmp +2; movabs rax, imm; mov rax, rdi; ret`: the jump lands in the immediate. -/
def intoImmediate (imm : List Nat) : List Nat :=
  [233, 2, 0, 0, 0, 72, 184] ++ imm ++ [72, 137, 248, 195]

/-- The immediate holds `mov rax, rdi; ret`: that is what runs, and it is right. -/
theorem jump_into_instruction_followed (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (twoProg Wo X) ⟨0⟩
      (twoCtx (intoImmediate [72, 137, 248, 195, 144, 144, 144, 144]) 7) = true := by kernel_rfl

/-- The immediate holds `xor eax, eax; ret`: it returns 0. -/
theorem jump_into_instruction (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (twoProg Wo X) ⟨0⟩
      (twoCtx (intoImmediate [49, 192, 195, 144, 144, 144, 144, 144]) 7) = false := by kernel_rfl

/-- `jmp` past the end of the function, into whatever follows it. -/
theorem jump_out_of_code (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (twoProg Wo X) ⟨0⟩
      (twoCtx [233, 0, 16, 0, 0, 72, 137, 248, 195] 4101) = false := by kernel_rfl

/-- `jmp` onto itself in block 1: never returns. -/
theorem spin_in_block (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (twoProg Wo X) ⟨0⟩
      (twoCtx [233, 0, 0, 0, 0, 233, 251, 255, 255, 255] 5) = false := by kernel_rfl

/-- `jmp` onto itself instead of to block 1: never returns. -/
theorem spin_on_edge (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (twoProg Wo X) ⟨0⟩
      (twoCtx [233, 251, 255, 255, 255, 72, 137, 248, 195] 5) = false := by kernel_rfl

/-- The same edge to where block 1 is: accepted. -/
theorem two_checked (Wo : Pcb.Oracle) (X : Exts) :
    checkFun (coreView Wo X) (twoProg Wo X) ⟨0⟩
      (twoCtx [233, 0, 0, 0, 0, 72, 137, 248, 195] 5) = true := by kernel_rfl

end X64.Examples
