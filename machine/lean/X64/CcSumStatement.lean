/- M1 on the compiler route, the trusted statement: `SumProgram` is `sum_u32_widened` in the
   compiler's input, and `SumsU32 code` says that `code` returns `SumSpec.sumList` of its
   `&[u32]` argument, the spec `M1Statement.lean` names. The rest is `CcStatement.lean`. -/
import machine.lean.X64.CcStatement
import SumSpec

namespace X64.Cc

/-- `fold(xs.len(), 0, acc.wrapping_add(xs[i] as u64))`, the loop of `sum_u32_widened`, in
    postfix: `param 1`, `const 0`, the head of the `fold`, the accumulator, the index, `get`,
    the wrapping add and the end of the `fold`. -/
def SumProgram (tags vals : List Nat) : Prop :=
  tags = [1, 0, 10, 11, 12, 9, 9, 14, 15, 13] ∧ vals = [1, 0, 0, 0, 0, 1, 3, 0, 0, 0]

/-- Every call of `code` on a `&[u32]` at `p` returns the sum of its elements. -/
def SumsU32 (code : List Nat) : Prop :=
  ∀ (o : Oracle) (addr p : Nat) (xs : List UInt32) (s : State), p < two64 →
    AtEntry code [p, xs.length] addr 80 s → SliceArg [p, xs.length] xs 80 s →
    ∃ k, Returns s (run o k s) 80 (SumSpec.sumList xs).toNat

end X64.Cc
