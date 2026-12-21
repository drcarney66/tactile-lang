/- The shape-v1 sum: its Core0 function, the hand-assembled code of
   `tools/x64model/examples/sum.s` and the certificate.  The back end emits the same bytes
   for `sum_u32_widened`.  Definitions only, so that the native bit-flip sweep can import it. -/
import machine.lean.X64.Check

namespace X64.Examples
open Pcb X64 X64.Chk

def pt (b a : Nat) : Pt := ⟨b, a⟩
def tg (o : CoreOp) : Tagged := ⟨o, .OpArith .Add .U⟩

def spec0 : FunSpec :=
  { contract := { pre := [], post := [], rows := ⟨false, true, []⟩ },
    heads := .leaf, types := .empty, linear := 0, exts := .leaf }

/-- `spec0` with the type table `ts` (at most 16 types), built by constructors so that the
    native sweep can run the checker on it. -/
def specOf (ts : List TyShape) : FunSpec :=
  let t (i : Nat) : Radix TyShape := match ts[i]? with | some s => .leaf s | none => .empty
  let types : Radix TyShape := .node ts.length (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7)
    (t 8) (t 9) (t 10) (t 11) (t 12) (t 13) (t 14) (t 15)
  { spec0 with types }

/-! ## `sum(xs: &[u32]) -> u64`

```
b0(xs):          r0 = len xs; jump b1(xs, 0, 0, r0)
b1(xs, i, s, n): r0 = i < n; br r0, b2(xs, i, s, n), b3((), xs, i, s, n)
b2(xs, i, s, n): r0 = xs[i] @0; r1 = widen r0; r2 = s +wrap r1; r3 = i + 1 @1
                 jump b1(xs, r3, r2, n)
b3(u, xs, i, s, n): return s
```
Types: 0 = slice, 1 = u64, 2 = bool, 3 = u32, 4 = unit. -/

def sum (Wo : Pcb.Oracle) (X : Exts) : Fun (CoreD Wo X) where
  arity := 1
  blocks := .node
    (.node .leaf 0
      { params := [0],
        body := [(.Op (tg .Len) [.Param 0], [1])],
        term := .Jump ⟨1, [.Param 0, .Lit (.Word .W64 0), .Lit (.Word .W64 0), .Res 0]⟩ } .leaf)
    1
    { params := [0, 1, 1, 1],
      body := [(.Op (tg (.Cmp .Lt .U .W64)) [.Param 1, .Param 3], [2])],
      term := .Branch (.Res 0) ⟨2, [.Param 0, .Param 1, .Param 2, .Param 3]⟩
        ⟨3, [.Lit .Unit, .Param 0, .Param 1, .Param 2, .Param 3]⟩ }
    (.node .leaf 2
      { params := [0, 1, 1, 1],
        body := [(.Op (tg .Index) [.Param 0, .Param 1], [3]),
                 (.Op (tg (.Widen .U .W32 .W64)) [.Res 0], [1]),
                 (.Op (tg (.Wrap .Add .W64 (.ArithWrap .Add .U .W64))) [.Param 2, .Res 1], [1]),
                 (.Op (tg (.Chk .Add .U .W64)) [.Param 1, .Lit (.Word .W64 1)], [1])],
        term := .Jump ⟨1, [.Param 0, .Res 3, .Res 2, .Param 3]⟩ }
      (.node .leaf 3
        { params := [4, 0, 1, 1, 1], body := [], term := .Return [.Param 3] } .leaf))
  entry := 0
  sites := .node .leaf 0 (pt 2 0) (.node .leaf 1 (pt 2 3) .leaf)
  spec := specOf [.Slice 3, .Word .W64, .Bool, .Word .W32, .Unit]

def sumProg (Wo : Pcb.Oracle) (X : Exts) : Prog (CoreD Wo X) :=
  { funs := .node .leaf ⟨0⟩ (sum Wo X) .leaf, externs := .leaf }

/-- The bytes of `examples/sum.s`. -/
def sumCode : List Nat :=
  [85, 72, 137, 229, 72, 129, 236, 192, 0, 0, 0, 72, 137, 125, 240, 72, 137, 117, 248, 72, 139,
   69, 248, 72, 137, 69, 232, 72, 139, 125, 240, 72, 139, 117, 248, 72, 186, 0, 0, 0, 0, 0, 0, 0,
   0, 72, 185, 0, 0, 0, 0, 0, 0, 0, 0, 76, 139, 69, 232, 233, 0, 0, 0, 0, 72, 137, 125, 216, 72,
   137, 117, 224, 72, 137, 85, 208, 72, 137, 77, 200, 76, 137, 69, 192, 72, 139, 69, 208, 72, 139,
   77, 192, 72, 57, 200, 15, 146, 192, 15, 182, 192, 72, 137, 69, 184, 72, 139, 69, 184, 72, 133,
   192, 15, 132, 25, 0, 0, 0, 72, 139, 125, 216, 72, 139, 117, 224, 72, 139, 85, 208, 72, 139, 77,
   200, 76, 139, 69, 192, 233, 25, 0, 0, 0, 72, 139, 125, 216, 72, 139, 117, 224, 72, 139, 85,
   208, 72, 139, 77, 200, 76, 139, 69, 192, 233, 152, 0, 0, 0, 72, 137, 125, 168, 72, 137, 117,
   176, 72, 137, 85, 160, 72, 137, 77, 152, 76, 137, 69, 144, 76, 139, 69, 168, 76, 139, 77, 176,
   72, 139, 85, 160, 76, 57, 202, 15, 131, 158, 0, 0, 0, 72, 184, 4, 0, 0, 0, 0, 0, 0, 0, 72, 15,
   175, 208, 73, 1, 208, 65, 139, 0, 72, 137, 69, 136, 72, 139, 69, 136, 72, 137, 69, 128, 72,
   139, 69, 152, 72, 139, 77, 128, 72, 1, 200, 72, 137, 133, 120, 255, 255, 255, 72, 139, 69, 160,
   72, 185, 1, 0, 0, 0, 0, 0, 0, 0, 72, 1, 200, 15, 130, 87, 0, 0, 0, 72, 137, 133, 112, 255, 255,
   255, 72, 139, 125, 168, 72, 139, 117, 176, 72, 139, 149, 112, 255, 255, 255, 72, 139, 141, 120,
   255, 255, 255, 76, 139, 69, 144, 233, 0, 255, 255, 255, 72, 137, 189, 96, 255, 255, 255, 72,
   137, 181, 104, 255, 255, 255, 72, 137, 149, 88, 255, 255, 255, 72, 137, 141, 80, 255, 255, 255,
   76, 137, 133, 72, 255, 255, 255, 72, 139, 133, 80, 255, 255, 255, 72, 137, 236, 93, 195, 15,
   11, 15, 11]

/-- `xs` in `rdi, rsi`; then `i`, `s`, `n` in `rdx, rcx, r8`. -/
def sumLocs : List Nat := [7, 6, 2, 1, 8]

def sumCert : FunCert :=
  { blocks :=
      [(0, { off := 11, locs := [7, 6], shapes := [.slice] }),
       (1, { off := 64, locs := sumLocs, shapes := [.slice, .w64, .w64, .w64] }),
       (2, { off := 168, locs := sumLocs, shapes := [.slice, .w64, .w64, .w64] }),
       (3, { off := 320, locs := sumLocs, shapes := [.unit, .slice, .w64, .w64, .w64] })],
    frame := 200, saved := [(5, 8)], rbpFrame := true, ret := .w64 }

def sumTraps : List (Nat × TrapCode) := [(367, ⟨.Bounds, ⟨0⟩, 0⟩), (369, ⟨.Overflow, ⟨0⟩, 1⟩)]

def sumCtx : Ctx := { code := sumCode, len := 371, fc := sumCert, traps := sumTraps }

end X64.Examples
