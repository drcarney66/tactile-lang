/- The trusted statement that ties the compiler's code to the program `tlc` elaborates from the
   source. `SumCore` is written at build time by `tlc --emit-core examples/sum_loop/main.tl`
   (`compiler/driver/core_lean.tl`); `AgreesWithCore0 code` says that `code` returns the word
   that this Core0 program returns, in the evaluator `Pcb.run_fun`. No specification of the sum
   and no compiler input appears here. -/
import machine.lean.X64.CcStatement
import pcb.lean.VC
import SumCore

namespace X64.Cc

/-- Every call of `code` on a `&[u32]` at `p` returns a word `v`, and in every program holding
    the elaborated `sum_u32_widened` at `f`, `f` run on the same slice returns `v` for some fuel
    and never ends any other way. The evaluator does not read `spec`. -/
def AgreesWithCore0 (code : List Nat) : Prop :=
  ∀ (o : Oracle) (addr p : Nat) (xs : List UInt32) (s : State), p < two64 →
    AtEntry code [p, xs.length] addr 80 s → SliceArg [p, xs.length] xs 80 s →
    ∃ k v, Returns s (run o k s) 80 v ∧
      ∀ (Wo : Pcb.Oracle) (E : Pcb.Exts) (spec : (Pcb.CoreD Wo E).Spec)
        (P : Pcb.Prog (Pcb.CoreD Wo E)) (f : Pcb.FunId),
        P.funs.get f = some (Tlc.Core.sum_u32_widened Wo E spec) → ∀ s0 : Pcb.CoreTrace,
          (∃ n, Pcb.run_fun P n f [Pcb.encU32s xs] s0 = some (.Ret [.Word .W64 v] s0)) ∧
          ∀ n out, Pcb.run_fun P n f [Pcb.encU32s xs] s0 = some out →
            out = .Ret [.Word .W64 v] s0

end X64.Cc
