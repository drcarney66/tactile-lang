/-
  examples/sum_loop/Proof.lean

  Hand-written reference proof that the Core0 program tlc elaborates from `main.tl` returns
  `SumSpec.sumList`, using the block rule of `pcb/lean/VC.lean`.

  `fn` is `sum_u32_widened` as elaborated: blocks, contract and loop clauses, source spans
  included. `sumEnv` is the `#[kernel]` binding of the two ghost functions. The invariant of
  the loop head is its own clauses (`loopClauses fn 1`) plus the shape of its parameters: the
  slice, two words and the length.

  The proofs about the program are chains of applications and rewrites (no `simp`, no
  `omega`), so that a synthesizer can build the same terms.
-/

import pcb.lean.VC
import SumSpec

namespace SumLoop
open Pcb
noncomputable section

/-! ## The Program -/

def fid : FunId := ⟨4318189739755162977⟩
def sumListRef : ExtRef := ⟨6828328107515217444⟩
def sumPrefixRef : ExtRef := ⟨16780040292224855637⟩

/-- `ensures acc == spec_sum_list(xs)` -/
def ensuresSum : Clause :=
  { name := none, span := { file := 0, lo := 738, hi := 770 },
    expr := (.Op .Eq (.cons (.Result 4) (.cons (.Call ⟨6828328107515217444⟩ (.cons (.Val (.Param 0)) .nil)) .nil))) }

/-- `invariant (i as Nat) <= xs.view().len()` -/
def invBound : Clause :=
  { name := none, span := { file := 0, lo := 879, hi := 918 },
    expr := (.Op .Le (.cons (.Val (.Param 1)) (.cons (.Op (.WordOp .Len) (.cons (.Val (.Param 0)) .nil)) .nil))) }

/-- `invariant acc == spec_sum_prefix(xs, i)` -/
def invAcc : Clause :=
  { name := none, span := { file := 0, lo := 927, hi := 966 },
    expr := (.Op .Eq (.cons (.Val (.Param 2)) (.cons (.Call ⟨16780040292224855637⟩ (.cons (.Val (.Param 0)) (.cons (.Val (.Param 1)) .nil))) .nil))) }

def headInvariants : List Clause := [invBound, invAcc]

def b0 (Wo : Oracle) (X : Exts) : Block (CoreD Wo X) :=
  { params := [1],
    body := [
      (.Op ⟨.Len, .MethodLen⟩ [.Param 0], [2])],
    term := .Jump { to := 1, args := [.Param 0, .Lit (.Word .W64 0), .Lit (.Word .W64 0), .Res 0] } }

/-- The loop head: `i < n`. -/
def b1 (Wo : Oracle) (X : Exts) : Block (CoreD Wo X) :=
  { params := [1, 2, 2, 2],
    body := [
      (.Op ⟨.Cmp .Lt .U .W64, .OpCmp .Lt .U⟩ [.Param 1, .Param 3], [4])],
    term := .Branch (.Res 0) { to := 2, args := [.Param 0, .Param 1, .Param 2, .Param 3] }
      { to := 3, args := [.Lit .Unit, .Param 0, .Param 1, .Param 2, .Param 3] } }

/-- The loop body: `acc = acc.wrapping_add(xs[i] as u64); i += 1`. -/
def b2 (Wo : Oracle) (X : Exts) : Block (CoreD Wo X) :=
  { params := [1, 2, 2, 2],
    body := [
      (.Op ⟨.Index, .SubscriptIdx⟩ [.Param 0, .Param 1], [0]),
      (.Op ⟨.Widen .U .W32 .W64, .CastAs .U .W64⟩ [.Res 0], [2]),
      (.Op ⟨.Wrap .Add .W64 (.ArithWrap .Add .U .W64), .MethodWrap .Add .U⟩ [.Param 2, .Res 1], [2]),
      (.Op ⟨.Chk .Add .U .W64, .OpArith .Add .U⟩ [.Param 1, .Lit (.Word .W64 1)], [2])],
    term := .Jump { to := 1, args := [.Param 0, .Res 3, .Res 2, .Param 3] } }

def b3 (Wo : Oracle) (X : Exts) : Block (CoreD Wo X) :=
  { params := [3, 1, 2, 2, 2],
    body := [],
    term := .Return [.Param 3] }

def fn (Wo : Oracle) (X : Exts) : Fun (CoreD Wo X) :=
  { arity := 1, entry := 0,
    blocks := .node (.node (.node .leaf 0 (b0 Wo X) .leaf) 1 (b1 Wo X) .leaf) 2 (b2 Wo X)
      (.node .leaf 3 (b3 Wo X) .leaf),
    sites := .node (.node .leaf 0 ⟨2, 0⟩ .leaf) 1 ⟨2, 3⟩ .leaf,
    spec :=
      { contract := { pre := [], post := [ensuresSum],
                      rows := { hasDiv := false, hasTrap := false, caps := [] } },
        heads := .node .leaf 1
          { inv := headInvariants, framed := [],
            decreases := some (.Op .IntSub (.cons (.Val (.Param 3)) (.cons (.Val (.Param 1)) .nil))) }
          .leaf,
        types := Radix.ofList [.Word .W32, .Slice 0, .Word .W64, .Unit, .Bool],
        linear := 0, exts := .leaf } }

def prog (Wo : Oracle) (X : Exts) : Prog (CoreD Wo X) :=
  { funs := .node .leaf fid (fn Wo X) .leaf, externs := .leaf }

/-! ## The Ghost Functions -/

/-- `#[kernel("SumSpec.sumList")]` and `#[kernel("SumSpec.sumPrefix")]` on Core0 values. -/
def sumEnv : SpecEnv := fun g args =>
  if g = sumListRef then
    match args with
    | [s] => (decU32s s).map fun xs => .Word .W64 (SumSpec.sumList xs).toNat
    | _ => none
  else if g = sumPrefixRef then
    match args with
    | [s, .Word .W64 i] => (decU32s s).map fun xs => .Word .W64 (SumSpec.sumPrefix xs i).toNat
    | _ => none
  else none

theorem sumEnv_sumList (xs : List UInt32) :
    sumEnv sumListRef [encU32s xs] = some (.Word .W64 (SumSpec.sumList xs).toNat) := by
  unfold sumEnv
  rw [ite_eq_left rfl]
  dsimp only
  rw [decU32s_encU32s]
  rfl

theorem sumEnv_sumPrefix (xs : List UInt32) (i : Nat) :
    sumEnv sumPrefixRef [encU32s xs, .Word .W64 i] =
      some (.Word .W64 (SumSpec.sumPrefix xs i).toNat) := by
  unfold sumEnv
  rw [ite_eq_right (show sumPrefixRef ≠ sumListRef by decide), ite_eq_left rfl]
  dsimp only
  rw [decU32s_encU32s]
  rfl

theorem sumPrefix_succ (xs : List UInt32) (i : Nat) (hi : i < xs.length) :
    (SumSpec.sumPrefix xs (i + 1)).toNat =
      ((SumSpec.sumPrefix xs i).toNat + (xs[i]'hi).toNat) % W.W64.modulus := by
  have h : SumSpec.sumPrefix xs (i + 1) =
      SumSpec.sumPrefix xs i + UInt64.ofNat (xs[i]'hi).toNat := by
    show (match xs[i]? with
      | some v => SumSpec.sumPrefix xs i + UInt64.ofNat v.toNat
      | none => SumSpec.sumPrefix xs i) = _
    rw [List.getElem?_eq_getElem hi]
  have hv : (xs[i]'hi).toNat < 2 ^ 64 := Nat.lt_trans (xs[i]'hi).toNat_lt (by decide)
  rw [h, UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hv]
  rfl

/-! ## Invariants and Postcondition -/

/-- The parameters of the loop head: the slice, `i`, `acc` and `xs.len()`. -/
def loopArgs (xs : List UInt32) (i acc : Nat) : List Val :=
  [encU32s xs, .Word .W64 i, .Word .W64 acc, .Word .W64 xs.length]

/-- Block invariants for `f`: the argument at the entry and the clauses of `f`'s loop head at
    block 1. Blocks 2 and 3 have none; they are run through from block 1. -/
def Inv {Wo : Oracle} {X : Exts} (f : Fun (CoreD Wo X)) (xs : List UInt32) (s0 : CoreTrace) :
    Nat → List Val → CoreTrace → Prop
  | 0, ps, s => s = s0 ∧ ps = [encU32s xs]
  | 1, ps, s => s = s0 ∧ ∃ i acc, i < W.W64.modulus ∧ acc < W.W64.modulus ∧
      ps = loopArgs xs i acc ∧
      Holds sumEnv [encU32s xs] (loopArgs xs i acc) [] (loopClauses f 1)
  | _ + 2, _, _ => False

/-- A return of `f` is one word satisfying its `ensures` clauses, with the trace unchanged. -/
def Post {Wo : Oracle} {X : Exts} (f : Fun (CoreD Wo X)) (xs : List UInt32) (s0 : CoreTrace)
    (vs : List Val) (s : CoreTrace) : Prop :=
  s = s0 ∧ ∃ r, r < W.W64.modulus ∧ vs = [.Word .W64 r] ∧
    Holds sumEnv [encU32s xs] [encU32s xs] vs f.spec.contract.post

/-- What the loop head's clauses say. -/
theorem headInv_iff (Wo : Oracle) (X : Exts) (xs : List UInt32) (olds : List Val) {i acc : Nat}
    (hn : xs.length < W.W64.modulus) (hi : i < W.W64.modulus) (ha : acc < W.W64.modulus) :
    Holds sumEnv olds (loopArgs xs i acc) [] (loopClauses (fn Wo X) 1) ↔
      i ≤ xs.length ∧ acc = (SumSpec.sumPrefix xs i).toNat := by
  have hI : evalSpec sumEnv olds (loopArgs xs i acc) [] (.Val (.Param 1)) =
      some (.word .W64 i) := evalSpec_param_word rfl hi
  have hLen : evalSpec sumEnv olds (loopArgs xs i acc) []
      (.Op (.WordOp .Len) (.cons (.Val (.Param 0)) .nil)) = some (.word .W64 xs.length) :=
    evalSpec_len rfl hn
  have hAcc : evalSpec sumEnv olds (loopArgs xs i acc) [] (.Val (.Param 2)) =
      some (.word .W64 acc) := evalSpec_param_word rfl ha
  have hXs : evalSpec sumEnv olds (loopArgs xs i acc) [] (.Val (.Param 0)) =
      some (.core (encU32s xs)) := evalSpec_param (v := encU32s xs) rfl
  have hCargs : specValsToCore [.core (encU32s xs), .word .W64 i] =
      some [encU32s xs, .Word .W64 i] := by
    show some [encU32s xs, .Word .W64 (i % W.W64.modulus)] = _
    rw [Nat.mod_eq_of_lt hi]
  have hPrefix : evalSpec sumEnv olds (loopArgs xs i acc) []
      (.Call sumPrefixRef (.cons (.Val (.Param 0)) (.cons (.Val (.Param 1)) .nil))) =
      some (.word .W64 (SumSpec.sumPrefix xs i).toNat) :=
    evalSpec_call_word (evalSpecs_two hXs hI) hCargs (sumEnv_sumPrefix xs i)
      (SumSpec.sumPrefix xs i).toNat_lt
  exact and_congr (evalSpec_le_iff hI hLen hi hn)
    (Iff.trans (and_iff_left True.intro)
      (evalSpec_eq_iff hAcc hPrefix ha (SumSpec.sumPrefix xs i).toNat_lt))

/-- What the `ensures` clause says of a returned word. -/
theorem post_iff (Wo : Oracle) (X : Exts) (xs : List UInt32) {r : Nat} (hr : r < W.W64.modulus) :
    Holds sumEnv [encU32s xs] [encU32s xs] [.Word .W64 r] (fn Wo X).spec.contract.post ↔
      r = (SumSpec.sumList xs).toNat := by
  have hRes : evalSpec sumEnv [encU32s xs] [encU32s xs] [.Word .W64 r] (.Result 4) =
      some (.word .W64 r) := evalSpec_result_word hr
  have hXs : evalSpec sumEnv [encU32s xs] [encU32s xs] [.Word .W64 r] (.Val (.Param 0)) =
      some (.core (encU32s xs)) := evalSpec_param (v := encU32s xs) rfl
  have hCargs : specValsToCore [.core (encU32s xs)] = some [encU32s xs] := rfl
  have hSum : evalSpec sumEnv [encU32s xs] [encU32s xs] [.Word .W64 r]
      (.Call sumListRef (.cons (.Val (.Param 0)) .nil)) =
      some (.word .W64 (SumSpec.sumList xs).toNat) :=
    evalSpec_call_word (evalSpecs_one hXs) hCargs (sumEnv_sumList xs)
      (SumSpec.sumList xs).toNat_lt
  exact Iff.trans (and_iff_left True.intro)
    (evalSpec_eq_iff hRes hSum hr (SumSpec.sumList xs).toNat_lt)

/-! ## The Blocks

`entry_step` and `head_step` run the code once. The partial proof closes the back edge with the
loop invariant, the termination proof with induction on what is left of the slice. -/

/-- The entry block goes to the loop head with `i = acc = 0`. -/
theorem entry_step (Wo : Oracle) (X : Exts) (xs : List UInt32) (hn : xs.length < W.W64.modulus)
    {I : Nat → List Val → CoreTrace → Prop} {Q : List Val → CoreTrace → Prop} {s : CoreTrace}
    (next : Cover (D := CoreD Wo X) (fn Wo X) I Q (.jump 1 (loopArgs xs 0 0) s)) :
    Cover (D := CoreD Wo X) (fn Wo X) I Q (blockExit (fn Wo X) 0 [encU32s xs] s) := by
  refine Cover.block (blk := b0 Wo X) (np := 1) rfl rfl rfl ?_
  refine Cover.op (nr' := 1) rfl (coreStepOp_len_encU32s X .MethodLen xs s hn) rfl rfl ?_
  refine Cover.term_jump rfl ?_
  exact next

/-- At the loop head with `i <= n`: the body and the head again, or a return of `acc`. -/
theorem head_step (Wo : Oracle) (X : Exts) (xs : List UInt32) (hlen : xs.length < 2 ^ 62)
    {I : Nat → List Val → CoreTrace → Prop} {Q : List Val → CoreTrace → Prop} {s : CoreTrace}
    {i acc : Nat} (hi : i < W.W64.modulus) (hle : i ≤ xs.length)
    (body : ∀ h : i < xs.length, Cover (D := CoreD Wo X) (fn Wo X) I Q
      (.jump 1 (loopArgs xs (i + 1) ((acc + (xs[i]'h).toNat) % W.W64.modulus)) s))
    (done : i = xs.length → Q [.Word .W64 acc] s) :
    Cover (D := CoreD Wo X) (fn Wo X) I Q (blockExit (fn Wo X) 1 (loopArgs xs i acc) s) := by
  have hn : xs.length < W.W64.modulus := Nat.lt_trans hlen (by decide)
  refine Cover.block (blk := b1 Wo X) (np := 4) rfl rfl rfl ?_
  refine Cover.op (nr' := 1) rfl (coreStepOp_ltU64 X (.OpCmp .Lt .U) i xs.length s hi hn) rfl rfl ?_
  refine Cover.term_branch (bv := natBlt i xs.length) rfl (fun hlt => ?_) (fun hge => ?_)
  · -- the body: block 2
    have hlt' : i < xs.length := natBlt_eq_true.mp hlt
    have hi1 : i + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hlt' hn
    refine Cover.edge rfl ?_
    refine Cover.enter (blk := b2 Wo X) (np := 4) rfl rfl rfl ?_
    refine Cover.op (nr' := 1) rfl (coreStepOp_index_encU32s X .SubscriptIdx xs i s hlt') rfl rfl ?_
    refine Cover.op (nr' := 2) rfl
      (coreStepOp_widen32 X (.CastAs .U .W64) _ s (xs[i]'hlt').toNat_lt) rfl rfl ?_
    refine Cover.op (nr' := 3) rfl
      (coreStepOp_wrapAdd64 X (.MethodWrap .Add .U) (.ArithWrap .Add .U .W64) acc _ s) rfl rfl ?_
    refine Cover.op (nr' := 4) rfl (coreStepOp_chkAdd64 X (.OpArith .Add .U) i 1 s hi1) rfl rfl ?_
    refine Cover.term_jump rfl ?_
    exact body hlt'
  · -- the exit: block 3 returns `acc`
    have hie : i = xs.length :=
      Nat.le_antisymm hle (Nat.le_of_not_lt (natBlt_eq_false.mp hge))
    refine Cover.edge rfl ?_
    refine Cover.enter (blk := b3 Wo X) (np := 5) rfl rfl rfl ?_
    exact Cover.term_return rfl (done hie)

theorem block0 (Wo : Oracle) (X : Exts) (xs : List UInt32) (s0 : CoreTrace)
    (hn : xs.length < W.W64.modulus) :
    BlockStep (fn Wo X) (Inv (fn Wo X) xs s0) (Post (fn Wo X) xs s0) 0 := by
  intro ps s h
  obtain ⟨hs, hps⟩ := h
  subst hps
  refine entry_step Wo X xs hn (Cover.cut ⟨hs, 0, 0, by decide, by decide, rfl, ?_⟩)
  exact (headInv_iff Wo X xs _ hn (by decide) (by decide)).mpr ⟨Nat.zero_le _, rfl⟩

theorem block1 (Wo : Oracle) (X : Exts) (xs : List UInt32) (s0 : CoreTrace)
    (hlen : xs.length < 2 ^ 62) :
    BlockStep (fn Wo X) (Inv (fn Wo X) xs s0) (Post (fn Wo X) xs s0) 1 := by
  have hn : xs.length < W.W64.modulus := Nat.lt_trans hlen (by decide)
  intro ps s h
  obtain ⟨hs, i, acc, hi, ha, hps, hinv⟩ := h
  subst hps
  have hInv := (headInv_iff Wo X xs _ hn hi ha).mp hinv
  refine head_step Wo X xs hlen hi hInv.1 (fun hlt => ?_) (fun hie => ⟨hs, acc, ha, rfl, ?_⟩)
  · have hi1 : i + 1 < W.W64.modulus := Nat.lt_of_le_of_lt hlt hn
    have ha1 : (acc + (xs[i]'hlt).toNat) % W.W64.modulus < W.W64.modulus :=
      Nat.mod_lt _ (by decide)
    refine Cover.cut ⟨hs, i + 1, _, hi1, ha1, rfl, ?_⟩
    refine (headInv_iff Wo X xs _ hn hi1 ha1).mpr ⟨hlt, ?_⟩
    rw [sumPrefix_succ xs i hlt, hInv.2]
  · have hsum : acc = (SumSpec.sumList xs).toNat := by
      rw [hie] at hInv
      exact hInv.2
    exact (post_iff Wo X xs ha).mpr hsum

theorem blocks_ok (Wo : Oracle) (X : Exts) (xs : List UInt32) (s0 : CoreTrace)
    (hlen : xs.length < 2 ^ 62) :
    ∀ b, BlockStep (fn Wo X) (Inv (fn Wo X) xs s0) (Post (fn Wo X) xs s0) b
  | 0 => block0 Wo X xs s0 (Nat.lt_trans hlen (by decide))
  | 1 => block1 Wo X xs s0 hlen
  | _ + 2 => fun _ _ h => False.elim h

/-! ## The Result

Both directions hold for any function with `fn`'s arity, entry and blocks: nothing below reads
`spec`. -/

/-- Every finished run returns `xs`'s sum and leaves the trace alone. -/
theorem returns_of_blocks (Wo : Oracle) (X : Exts) (P : Prog (CoreD Wo X)) (f : FunId)
    (fd : Fun (CoreD Wo X)) (hf : P.funs.get f = some fd) (harity : fd.arity = 1)
    (hentry : fd.entry = 0) (hb : (fn Wo X).blocks = fd.blocks) (xs : List UInt32)
    (hlen : xs.length < 2 ^ 62) (s0 : CoreTrace) (n : Nat) (out : Out (CoreD Wo X))
    (h : run_fun P n f [encU32s xs] s0 = some out) :
    out = .Ret [.Word .W64 (SumSpec.sumList xs).toNat] s0 := by
  obtain ⟨vs, s', hout, hq⟩ :=
    vc_sound P f fd hf (Inv (fn Wo X) xs s0) (Post (fn Wo X) xs s0)
      (fun b => BlockStep.congr hb (blocks_ok Wo X xs s0 hlen b)) [encU32s xs] s0
      (by rw [harity]; rfl) (by rw [hentry]; exact ⟨rfl, rfl⟩) n out h
  obtain ⟨hs, r, hr, hvs, hpost⟩ := hq
  subst hvs
  rw [hout, hs, (post_iff Wo X xs hr).mp hpost]

/-- From the loop head the code finishes with the sum: no invariant, so no run is assumed. -/
theorem head_total (Wo : Oracle) (X : Exts) (xs : List UInt32) (hlen : xs.length < 2 ^ 62)
    (s : CoreTrace) :
    ∀ m i acc : Nat, xs.length = i + m → acc = (SumSpec.sumPrefix xs i).toNat →
      Cover (D := CoreD Wo X) (fn Wo X) (fun _ _ _ => False)
        (fun vs s' => vs = [.Word .W64 (SumSpec.sumList xs).toNat] ∧ s' = s)
        (.jump 1 (loopArgs xs i acc) s)
  | 0, i, acc, hm, hacc => by
    have hn : xs.length < W.W64.modulus := Nat.lt_trans hlen (by decide)
    refine .step (head_step Wo X xs hlen (Nat.lt_of_le_of_lt (by omega) hn) (by omega)
      (fun hlt => absurd hlt (by omega)) (fun hie => ⟨?_, rfl⟩))
    rw [hacc, hie]
    rfl
  | m + 1, i, acc, hm, hacc => by
    have hn : xs.length < W.W64.modulus := Nat.lt_trans hlen (by decide)
    refine .step (head_step Wo X xs hlen (Nat.lt_of_le_of_lt (by omega) hn) (by omega)
      (fun hlt => head_total Wo X xs hlen s m (i + 1) _ (by omega) ?_) (fun hie => ⟨?_, rfl⟩))
    · rw [sumPrefix_succ xs i hlt, hacc]
    · rw [hacc, hie]
      rfl

/-- ... and some run finishes: the two together say the function returns the sum. -/
theorem terminates_of_blocks (Wo : Oracle) (X : Exts) (P : Prog (CoreD Wo X)) (f : FunId)
    (fd : Fun (CoreD Wo X)) (hf : P.funs.get f = some fd) (harity : fd.arity = 1)
    (hentry : fd.entry = 0) (hb : (fn Wo X).blocks = fd.blocks) (xs : List UInt32)
    (hlen : xs.length < 2 ^ 62) (s0 : CoreTrace) :
    ∃ n, run_fun P n f [encU32s xs] s0 = some (.Ret [.Word .W64 (SumSpec.sumList xs).toNat] s0) := by
  have hn : xs.length < W.W64.modulus := Nat.lt_trans hlen (by decide)
  have hc : Cover (D := CoreD Wo X) (fn Wo X) (fun _ _ _ => False)
      (fun vs s' => vs = [.Word .W64 (SumSpec.sumList xs).toNat] ∧ s' = s0)
      (.jump 0 [encU32s xs] s0) :=
    .step (entry_step Wo X xs hn
      (head_total Wo X xs hlen s0 xs.length 0 0 (Nat.zero_add _).symm rfl))
  obtain ⟨n, vs, s', hrun, hvs, hs⟩ := vc_total P f fd hf [encU32s xs] s0 (by rw [harity]; rfl)
    (by rw [hentry]; exact Cover.congr hb hc)
  exact ⟨n, by rw [hrun, hvs, hs]⟩

/-- In any program holding `fn` at `fid`: for a slice shorter than `2 ^ 62`, every finished run
    returns `xs`'s sum and leaves the trace alone. -/
theorem sum_u32_widened_returns (Wo : Oracle) (X : Exts) (P : Prog (CoreD Wo X))
    (hP : P.funs.get fid = some (fn Wo X)) (xs : List UInt32) (hlen : xs.length < 2 ^ 62)
    (s0 : CoreTrace) (n : Nat) (out : Out (CoreD Wo X))
    (h : run_fun P n fid [encU32s xs] s0 = some out) :
    out = .Ret [.Word .W64 (SumSpec.sumList xs).toNat] s0 :=
  returns_of_blocks Wo X P fid (fn Wo X) hP rfl rfl rfl xs hlen s0 n out h

theorem sum_u32_widened_correct (Wo : Oracle) (X : Exts) (xs : List UInt32)
    (hlen : xs.length < 2 ^ 62) (n : Nat) (out : Out (CoreD Wo X))
    (h : run_fun (prog Wo X) n fid [encU32s xs] [] = some out) :
    out = .Ret [.Word .W64 (SumSpec.sumList xs).toNat] [] :=
  sum_u32_widened_returns Wo X (prog Wo X) rfl xs hlen [] n out h

/-- A closed world and no ghost operations: with them the runs below reduce to values. -/
def noWorld : Oracle := ⟨fun _ _ _ => []⟩
def noExts : Exts := ⟨fun _ _ => none⟩

/-- The theorem is not vacuous: runs do finish. -/
theorem sum_u32_widened_runs :
    run_fun (prog noWorld noExts) 100 fid [encU32s [10, 20, 30, 40]] [] =
      some (.Ret [.Word .W64 100] []) ∧
    run_fun (prog noWorld noExts) 100 fid [encU32s []] [] = some (.Ret [.Word .W64 0] []) ∧
    run_fun (prog noWorld noExts) 100 fid [encU32s [0xffffffff, 0xffffffff]] [] =
      some (.Ret [.Word .W64 0x1fffffffe] []) :=
  ⟨rfl, rfl, rfl⟩

end
end SumLoop
