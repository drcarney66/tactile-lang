/- `kernel_rfl` proves `lhs = rhs` by `Eq.refl`, leaving the comparison to the kernel.
   Unlike `decide +kernel` the statement may mention variables (the oracle and extern
   semantics a program is quantified over). -/
import Lean.Elab.Tactic

open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← g.getType
  let some (_, _, rhs) := t.eq? | throwError "kernel_rfl: not an equality"
  g.assign (← mkExpectedTypeHint (← mkEqRefl rhs) t)
  replaceMainGoal []
