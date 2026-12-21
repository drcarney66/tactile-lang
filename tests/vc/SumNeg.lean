/-
  tests/vc/SumNeg.lean

  Negative tests for the block rule on the sum (`examples/sum_loop/Proof.lean`). Each variant
  has one change: the postcondition `acc == 0`, no accumulator invariant, or `acc = xs[i]` as
  the loop body.

  - `*_run`, `*_violates`: on `[1, 2]` the wrong program and the wrong postcondition return a
    value that breaks the clause.
  - `*_unprovable`: for those two, no block invariants at all pass.
  - `*_step_fails`: the written invariants fail at the loop head, in all three variants. Without
    the accumulator invariant the program is still right, but the head's remaining clause says
    nothing about `acc`: it lets in `i = 2, acc = 7`, from which the block returns 7.
-/

import examples.sum_loop.Proof

namespace SumNeg
open Pcb SumLoop
noncomputable section

abbrev D : Dialect := CoreD noWorld noExts

def progOf (f : Fun D) : Prog D := { funs := .node .leaf fid f .leaf, externs := .leaf }

/-! ## The Variants -/

/-- `ensures acc == 0` -/
def ensuresZero : Clause :=
  { ensuresSum with expr := .Op .Eq (.cons (.Result 4) (.cons (.Val (.Lit (.Word .W64 0))) .nil)) }

def fnAcc0 : Fun D :=
  { fn noWorld noExts with
    spec := { (fn noWorld noExts).spec with
      contract := { (fn noWorld noExts).spec.contract with post := [ensuresZero] } } }

/-- The loop head without `invariant acc == spec_sum_prefix(xs, i)`. -/
def fnNoInv : Fun D :=
  { fn noWorld noExts with
    spec := { (fn noWorld noExts).spec with
      heads := .node .leaf 1 { inv := [invBound], framed := [], decreases := none } .leaf } }

/-- `acc = xs[i] as u64` instead of `acc = acc.wrapping_add(xs[i] as u64)`. -/
def b2Replace : Block D :=
  { params := [1, 2, 2, 2],
    body := [
      (.Op ⟨.Index, .SubscriptIdx⟩ [.Param 0, .Param 1], [0]),
      (.Op ⟨.Widen .U .W32 .W64, .CastAs .U .W64⟩ [.Res 0], [2]),
      (.Op ⟨.Chk .Add .U .W64, .OpArith .Add .U⟩ [.Param 1, .Lit (.Word .W64 1)], [2])],
    term := .Jump { to := 1, args := [.Param 0, .Res 2, .Res 1, .Param 3] } }

def fnBody : Fun D :=
  { fn noWorld noExts with
    blocks := .node (.node (.node .leaf 0 (b0 noWorld noExts) .leaf) 1 (b1 noWorld noExts) .leaf)
      2 b2Replace (.node .leaf 3 (b3 noWorld noExts) .leaf),
    sites := .node .leaf 0 ⟨2, 0⟩ (.node .leaf 1 ⟨2, 2⟩ .leaf) }

/-! ## `ensures acc == 0` -/

theorem acc0_run :
    run_fun (progOf fnAcc0) 100 fid [encU32s [1, 2]] [] = some (.Ret [.Word .W64 3] []) := rfl

theorem acc0_violates :
    ¬ Holds sumEnv [encU32s [1, 2]] [encU32s [1, 2]] [.Word .W64 3] fnAcc0.spec.contract.post := by
  intro h
  have h3 : (3 : Nat) = 0 :=
    (evalSpec_eq_iff (w1 := .W64) (w2 := .W64) (evalSpec_result_word (by decide)) rfl
      (by decide) (by decide)).mp h.1
  exact absurd h3 (by decide)

theorem acc0_unprovable :
    ¬ ∃ I : Nat → List Val → CoreTrace → Prop,
      (∀ b, BlockStep fnAcc0 I (Post fnAcc0 [1, 2] []) b) ∧ I 0 [encU32s [1, 2]] [] := by
  intro ⟨I, h, h0⟩
  obtain ⟨vs, s', hout, hq⟩ := vc_sound (progOf fnAcc0) fid fnAcc0 rfl I (Post fnAcc0 [1, 2] []) h
    [encU32s [1, 2]] [] rfl h0 100 _ acc0_run
  cases hout
  obtain ⟨_, r, _, hvs, hpost⟩ := hq
  exact acc0_violates hpost

theorem acc0_step_fails :
    ¬ BlockStep fnAcc0 (Inv fnAcc0 [1, 2] []) (Post fnAcc0 [1, 2] []) 1 := by
  intro h
  -- the state at the loop exit: `i = 2`, `acc = 3`
  have hI : Inv fnAcc0 [1, 2] [] 1 (loopArgs [1, 2] 2 3) [] :=
    ⟨rfl, 2, 3, by decide, by decide, rfl,
      (headInv_iff noWorld noExts [1, 2] _ (by decide) (by decide) (by decide)).mpr
        ⟨by decide, rfl⟩⟩
  have hc := h _ _ hI
  have e1 : blockExit fnAcc0 1 (loopArgs [1, 2] 2 3) [] =
      .jump 3 [.Unit, encU32s [1, 2], .Word .W64 2, .Word .W64 3, .Word .W64 2] [] := rfl
  rw [e1] at hc
  cases hc with
  | cut h3 => exact h3
  | step h3 =>
    have e3 : blockExit fnAcc0 3
        [.Unit, encU32s [1, 2], .Word .W64 2, .Word .W64 3, .Word .W64 2] [] =
        .ret [.Word .W64 3] [] := rfl
    rw [e3] at h3
    cases h3 with
    | ret hq =>
      obtain ⟨_, r, _, _, hpost⟩ := hq
      exact acc0_violates hpost

/-! ## No Accumulator Invariant -/

theorem noinv_step_fails :
    ¬ BlockStep fnNoInv (Inv fnNoInv [1, 2] []) (Post fnNoInv [1, 2] []) 1 := by
  intro h
  have hI : Inv fnNoInv [1, 2] [] 1 (loopArgs [1, 2] 2 7) [] :=
    ⟨rfl, 2, 7, by decide, by decide, rfl,
      (evalSpec_le_iff (w1 := .W64) (w2 := .W64) (evalSpec_param_word rfl (by decide))
        (evalSpec_len rfl (by decide)) (by decide) (by decide)).mpr (by decide),
      True.intro⟩
  have hc := h _ _ hI
  have e1 : blockExit fnNoInv 1 (loopArgs [1, 2] 2 7) [] =
      .jump 3 [.Unit, encU32s [1, 2], .Word .W64 2, .Word .W64 7, .Word .W64 2] [] := rfl
  rw [e1] at hc
  cases hc with
  | cut h3 => exact h3
  | step h3 =>
    have e3 : blockExit fnNoInv 3
        [.Unit, encU32s [1, 2], .Word .W64 2, .Word .W64 7, .Word .W64 2] [] =
        .ret [.Word .W64 7] [] := rfl
    rw [e3] at h3
    cases h3 with
    | ret hq =>
      obtain ⟨_, r, _, hvs, hpost⟩ := hq
      cases hvs
      have h7 : (7 : Nat) = (SumSpec.sumList [1, 2]).toNat :=
        (post_iff noWorld noExts [1, 2] (by decide)).mp hpost
      exact absurd h7 (by decide)

/-! ## `acc = xs[i]` -/

theorem body_run :
    run_fun (progOf fnBody) 100 fid [encU32s [1, 2]] [] = some (.Ret [.Word .W64 2] []) := rfl

theorem body_violates :
    ¬ Holds sumEnv [encU32s [1, 2]] [encU32s [1, 2]] [.Word .W64 2] fnBody.spec.contract.post := by
  intro h
  have h2 : (2 : Nat) = (SumSpec.sumList [1, 2]).toNat :=
    (post_iff noWorld noExts [1, 2] (by decide)).mp h
  exact absurd h2 (by decide)

theorem body_unprovable :
    ¬ ∃ I : Nat → List Val → CoreTrace → Prop,
      (∀ b, BlockStep fnBody I (Post fnBody [1, 2] []) b) ∧ I 0 [encU32s [1, 2]] [] := by
  intro ⟨I, h, h0⟩
  obtain ⟨vs, s', hout, hq⟩ := vc_sound (progOf fnBody) fid fnBody rfl I (Post fnBody [1, 2] []) h
    [encU32s [1, 2]] [] rfl h0 100 _ body_run
  cases hout
  obtain ⟨_, r, _, hvs, hpost⟩ := hq
  exact body_violates hpost

theorem body_step_fails :
    ¬ BlockStep fnBody (Inv fnBody [1, 2] []) (Post fnBody [1, 2] []) 1 := by
  intro h
  -- after one iteration: `i = 1`, `acc = 1`
  have hI : Inv fnBody [1, 2] [] 1 (loopArgs [1, 2] 1 1) [] :=
    ⟨rfl, 1, 1, by decide, by decide, rfl,
      (headInv_iff noWorld noExts [1, 2] _ (by decide) (by decide) (by decide)).mpr
        ⟨by decide, rfl⟩⟩
  have hc := h _ _ hI
  have e1 : blockExit fnBody 1 (loopArgs [1, 2] 1 1) [] =
      .jump 2 [encU32s [1, 2], .Word .W64 1, .Word .W64 1, .Word .W64 2] [] := rfl
  rw [e1] at hc
  -- `acc` after the second iteration is `xs[1] = 2`, so the loop head's invariant is false there
  have hbad : ¬ Inv fnBody [1, 2] [] 1 (loopArgs [1, 2] 2 2) [] := by
    intro ⟨_, i, acc, hi, ha, hps, hinv⟩
    cases hps
    have := ((headInv_iff noWorld noExts [1, 2] _ (by decide) (by decide) (by decide)).mp hinv).2
    exact absurd this (by decide)
  cases hc with
  | cut h2 => exact h2
  | step h2 =>
    have e2 : blockExit fnBody 2 [encU32s [1, 2], .Word .W64 1, .Word .W64 1, .Word .W64 2] [] =
        .jump 1 (loopArgs [1, 2] 2 2) [] := rfl
    rw [e2] at h2
    cases h2 with
    | cut h1 => exact hbad h1
    | step h1 =>
      have e3 : blockExit fnBody 1 (loopArgs [1, 2] 2 2) [] =
          .jump 3 [.Unit, encU32s [1, 2], .Word .W64 2, .Word .W64 2, .Word .W64 2] [] := rfl
      rw [e3] at h1
      cases h1 with
      | cut h3 => exact h3
      | step h3 =>
        have e4 : blockExit fnBody 3
            [.Unit, encU32s [1, 2], .Word .W64 2, .Word .W64 2, .Word .W64 2] [] =
            .ret [.Word .W64 2] [] := rfl
        rw [e4] at h3
        cases h3 with
        | ret hq =>
          obtain ⟨_, r, _, _, hpost⟩ := hq
          exact body_violates hpost

end
end SumNeg
