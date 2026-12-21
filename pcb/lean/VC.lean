/-
  pcb/lean/VC.lean
  Tactile Core Calculus (L2 `pcb`): Block-Invariant Verification Conditions for Core0.

  - `blockExit fd b ps s`: how block `b` ends on parameters `ps` (jump, return or failure).
  - `Cover fd I Q e`: exit `e` reaches a block satisfying its invariant `I`, or a return
    satisfying `Q`. A block without an invariant of its own is run through (`Cover.step`).
    `BlockStep fd I Q b` is the condition to prove for block `b`.
  - `vc_sound`: if every block passes `BlockStep` and the arguments satisfy the entry block's
    invariant, every finished `run_fun` returns values satisfying `Q`, so it does not trap.
    Partial correctness: nothing says the run finishes.
  - `vc_total`: a cover that uses no invariant (`I` always `False`) does show that it finishes.
    `Cover.congr`, `BlockStep.congr`: these depend on the function only through its blocks.
    A block that calls (`Call`, `CallInd`, `TailCall`) cannot be proved with this rule.
  - Step lemmas (`Cover.op`, `Cover.term_jump`, ...) and `coreStepOp_*` equations, so that a
    block proof is a chain of applications.
  - `encU32s` / `decU32s`: a `&[u32]` argument.
  - `Holds env olds vars res`: contract clauses are true, where `env : SpecEnv` gives the
    ghost constants (`#[kernel]` bindings) their meaning.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `partial`/`unsafe`.
-/

import pcb.lean.Rel

namespace Pcb
noncomputable section

/-! ## 1. Symbolic Exit of One Block -/

/-- How a block ends: a transfer to block `b`, a return, or anything else. -/
inductive BlockExit (D : Dialect) : Type where
  | jump : Nat → List D.Val → D.St → BlockExit D
  | ret  : List D.Val → D.St → BlockExit D
  | fail : BlockExit D

/-- Exit through the control-flow edge `e`. -/
def edgeExit {D : Dialect} (np nr : Nat) (env : Radix D.Val) (s : D.St) (e : Edge D) :
    BlockExit D :=
  match evalOpnds np nr env e.args with
  | none => .fail
  | some vs => .jump e.to vs s

/-- Exit through a terminator, mirroring `runTermStep`. -/
def termExit {D : Dialect} (np nr : Nat) (env : Radix D.Val) (s : D.St) : Term D → BlockExit D
  | .Jump e => edgeExit np nr env s e
  | .Branch c t e =>
    match evalOpnd np nr env c with
    | none => .fail
    | some cv =>
      match D.test cv with
      | some true => edgeExit np nr env s t
      | some false => edgeExit np nr env s e
      | none => .fail
  | .Switch scrut tbl dflt =>
    match evalOpnd np nr env scrut with
    | none => .fail
    | some sv =>
      match D.key sv with
      | none => .fail
      | some k => edgeExit np nr env s (match tbl.getNat k with | some e => e | none => dflt)
  | .Return os =>
    match evalOpnds np nr env os with
    | none => .fail
    | some vs => .ret vs s
  | .TailCall _ _ => .fail
  | .Trap _ => .fail

/-- Exit of the remaining instructions `rem` followed by `term`, mirroring `runInstsStep`. -/
def instsExit {D : Dialect} (np depth : Nat) (term : Term D) :
    List (Inst D × List D.Ty) → Nat → Radix D.Val → D.St → BlockExit D
  | [], nr, env, s => termExit np nr env s term
  | (.Op o args, tys) :: rest, nr, env, s =>
    match evalOpnds np nr env args with
    | none => .fail
    | some vals =>
      match D.op o vals s with
      | .Next res s' =>
        match Nat.beq res.length tys.length with
        | false => .fail
        | true =>
          instsExit np depth term rest (nr + res.length) (bindResults depth (np + nr) res env) s'
      | .Trap _ => .fail
      | .Exhausted => .fail
      | .Stuck => .fail
  | (.Call _ _, _) :: _, _, _, _ => .fail
  | (.CallInd _ _, _) :: _, _, _, _ => .fail

/-- Exit of block `b` of `fd` entered with parameters `ps`, mirroring `enterBlockStep`. -/
def blockExit {D : Dialect} (fd : Fun D) (b : Nat) (ps : List D.Val) (s : D.St) : BlockExit D :=
  match fd.blocks.getNat b with
  | none => .fail
  | some blk =>
    match Nat.beq ps.length blk.params.length with
    | false => .fail
    | true =>
      instsExit ps.length (Radix.depthFor (ps.length + countBlockRes blk.body)) blk.term blk.body 0
        (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps) s

/-! ## 2. The Evaluator Follows the Block Exit -/

/-- `r` is what the evaluator produces for a block with this exit, `n` fuel units left for the
    blocks after it. -/
def BlockExit.Sim {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (r : Option (Out D)) :
    BlockExit D → Prop
  | .jump b ps s => r = run_block p n f b ps s
  | .ret vs s => r = some (.Ret vs s)
  | .fail => True

theorem edgeExit_sim {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (np nr : Nat)
    (env : Radix D.Val) (s : D.St) (e : Edge D) :
    (edgeExit np nr env s e).Sim p n f
      (match evalOpnds np nr env e.args with
       | none => some .Stuck
       | some vs => runCore p n (.block f e.to vs s)) := by
  unfold edgeExit
  cases evalOpnds np nr env e.args with
  | none => exact True.intro
  | some vs => exact Eq.refl _

theorem termExit_sim {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b atIdx np nr : Nat) (env : Radix D.Val) (s : D.St) (term : Term D) :
    (termExit np nr env s term).Sim p n f
      (runTermStep p (runCore p n) f fd b atIdx np nr env term s) := by
  cases term with
  | Jump e => exact edgeExit_sim p n f np nr env s e
  | Branch c t e =>
    unfold termExit runTermStep
    dsimp only
    cases evalOpnd np nr env c with
    | none => exact True.intro
    | some cv =>
      dsimp only
      cases D.test cv with
      | none => exact True.intro
      | some bv =>
        cases bv with
        | true => exact edgeExit_sim p n f np nr env s t
        | false => exact edgeExit_sim p n f np nr env s e
  | Switch scrut tbl dflt =>
    unfold termExit runTermStep
    dsimp only
    cases evalOpnd np nr env scrut with
    | none => exact True.intro
    | some sv =>
      dsimp only
      cases D.key sv with
      | none => exact True.intro
      | some k => exact edgeExit_sim p n f np nr env s _
  | TailCall callee args => exact True.intro
  | Return os =>
    unfold termExit runTermStep
    dsimp only
    cases evalOpnds np nr env os with
    | none => exact True.intro
    | some vs => exact Eq.refl _
  | Trap code => exact True.intro

theorem instsExit_sim {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D) (b : Nat)
    (blk : Block D) (np depth : Nat) :
    ∀ (rem : List (Inst D × List D.Ty)) (atIdx nr : Nat) (env : Radix D.Val) (s : D.St),
      (instsExit np depth blk.term rem nr env s).Sim p n f
        (runInstsStep p (runCore p n) f fd b blk atIdx np nr depth env rem s)
  | [], atIdx, nr, env, s => termExit_sim p n f fd b atIdx np nr env s blk.term
  | (.Op o args, tys) :: rest, atIdx, nr, env, s => by
    unfold instsExit runInstsStep
    dsimp only
    cases evalOpnds np nr env args with
    | none => exact True.intro
    | some vals =>
      dsimp only
      cases D.op o vals s with
      | Next res s' =>
        dsimp only
        cases Nat.beq res.length tys.length with
        | false => exact True.intro
        | true => exact instsExit_sim p n f fd b blk np depth rest _ _ _ _
      | Trap _ => exact True.intro
      | Exhausted => exact True.intro
      | Stuck => exact True.intro
  | (.Call _ _, _) :: _, _, _, _, _ => True.intro
  | (.CallInd _ _, _) :: _, _, _, _, _ => True.intro

theorem blockExit_sim {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (hf : p.funs.get f = some fd) (b : Nat) (ps : List D.Val) (s : D.St) :
    (blockExit fd b ps s).Sim p n f (run_block p (n + 1) f b ps s) := by
  have h : run_block p (n + 1) f b ps s = enterBlockStep p (runCore p n) f fd b ps s := by
    show runStep p (runCore p n) (.block f b ps s) = _
    unfold runStep
    dsimp only
    rw [hf]
  rw [h]
  unfold blockExit enterBlockStep
  cases fd.blocks.getNat b with
  | none => exact True.intro
  | some blk =>
    dsimp only
    cases Nat.beq ps.length blk.params.length with
    | false => exact True.intro
    | true => exact instsExit_sim p n f fd b blk _ _ blk.body 0 0 _ s

/-! ## 3. The Block Rule and Its Soundness -/

/-- Exit `e` ends well: in a block whose invariant `I` holds (`cut`), in a block that itself
    ends well (`step`), or in a return satisfying `Q` (`ret`). -/
inductive Cover {D : Dialect} (fd : Fun D) (I : Nat → List D.Val → D.St → Prop)
    (Q : List D.Val → D.St → Prop) : BlockExit D → Prop where
  | cut  : ∀ {b ps s}, I b ps s → Cover fd I Q (.jump b ps s)
  | step : ∀ {b ps s}, Cover fd I Q (blockExit fd b ps s) → Cover fd I Q (.jump b ps s)
  | ret  : ∀ {vs s}, Q vs s → Cover fd I Q (.ret vs s)

/-- The condition to prove for block `b`: entered in a state satisfying its invariant, it ends
    well. A block with invariant `False` passes trivially. -/
def BlockStep {D : Dialect} (fd : Fun D) (I : Nat → List D.Val → D.St → Prop)
    (Q : List D.Val → D.St → Prop) (b : Nat) : Prop :=
  ∀ ps s, I b ps s → Cover fd I Q (blockExit fd b ps s)

/-- Soundness from any block whose exit is covered. -/
theorem vc_sound_jump {D : Dialect} (p : Prog D) (f : FunId) (fd : Fun D)
    (hf : p.funs.get f = some fd) (I : Nat → List D.Val → D.St → Prop)
    (Q : List D.Val → D.St → Prop) (h : ∀ b, BlockStep fd I Q b) :
    ∀ (n b : Nat) (ps : List D.Val) (s : D.St) (out : Out D),
      Cover fd I Q (.jump b ps s) → run_block p n f b ps s = some out →
      ∃ vs s', out = .Ret vs s' ∧ Q vs s'
  | 0, _, _, _, _, _, hrun => nomatch hrun
  | n + 1, b, ps, s, out, hc, hrun => by
    have hx : Cover fd I Q (blockExit fd b ps s) := by
      cases hc with
      | cut hI => exact h b ps s hI
      | step hs => exact hs
    have hsim := blockExit_sim p n f fd hf b ps s
    revert hx hsim
    cases blockExit fd b ps s with
    | jump b' ps' s' =>
      intro hx hsim
      have hsim' : run_block p (n + 1) f b ps s = run_block p n f b' ps' s' := hsim
      exact vc_sound_jump p f fd hf I Q h n b' ps' s' out hx (hsim'.symm.trans hrun)
    | ret vs s' =>
      intro hx hsim
      have hsim' : run_block p (n + 1) f b ps s = some (.Ret vs s') := hsim
      cases hx with
      | ret hQ => exact ⟨vs, s', Option.some.inj (hrun.symm.trans hsim'), hQ⟩
    | fail =>
      intro hx _
      nomatch hx

/-- Soundness of the block rule: if every block passes `BlockStep` and the entry block's
    invariant holds of the arguments, every finished run returns values satisfying `Q`. In
    particular it does not trap, and it is neither stuck nor out of a resource. -/
theorem vc_sound {D : Dialect} (p : Prog D) (f : FunId) (fd : Fun D)
    (hf : p.funs.get f = some fd) (I : Nat → List D.Val → D.St → Prop)
    (Q : List D.Val → D.St → Prop) (h : ∀ b, BlockStep fd I Q b)
    (args : List D.Val) (s : D.St) (hargs : args.length = fd.arity) (hentry : I fd.entry args s)
    (n : Nat) (out : Out D) (hrun : run_fun p n f args s = some out) :
    ∃ vs s', out = .Ret vs s' ∧ Q vs s' := by
  cases n with
  | zero => nomatch hrun
  | succ n =>
    have hbeq : Nat.beq args.length fd.arity = true := hargs ▸ Nat.beq_refl _
    rw [run_fun_succ, hf] at hrun
    dsimp only at hrun
    rw [hbeq] at hrun
    exact vc_sound_jump p f fd hf I Q h (n + 1) fd.entry args s out (Cover.cut hentry) hrun

/-! ## 4. Step Lemmas -/

namespace Cover

variable {D : Dialect} {fd : Fun D} {I : Nat → List D.Val → D.St → Prop}
  {Q : List D.Val → D.St → Prop}

/-! The number of parameters `np` of a block and the number of results `nr` so far index the
environment. Callers give them as literals (`np`, `nr'`): Lean's elaborator does not reduce a
lookup at an index such as `[x].length + 0`, which has a free variable inside. -/

/-- Start a block: the goal becomes its instruction list on the initial environment. -/
theorem block {b np : Nat} {ps : List D.Val} {s : D.St} {blk : Block D}
    (hb : fd.blocks.getNat b = some blk) (hps : ps.length = np) (hp : blk.params.length = np)
    (k : Cover fd I Q (instsExit np (Radix.depthFor (np + countBlockRes blk.body))
      blk.term blk.body 0
      (Radix.ofListDepth (Radix.depthFor (np + countBlockRes blk.body)) ps) s)) :
    Cover fd I Q (blockExit fd b ps s) := by
  have hbeq : Nat.beq ps.length blk.params.length = true := by rw [hps, hp, Nat.beq_refl]
  unfold blockExit
  rw [hb]
  dsimp only
  rw [hbeq, hps]
  exact k

/-- Run through a block that has no invariant of its own. -/
theorem enter {b np : Nat} {ps : List D.Val} {s : D.St} {blk : Block D}
    (hb : fd.blocks.getNat b = some blk) (hps : ps.length = np) (hp : blk.params.length = np)
    (k : Cover fd I Q (instsExit np (Radix.depthFor (np + countBlockRes blk.body))
      blk.term blk.body 0
      (Radix.ofListDepth (Radix.depthFor (np + countBlockRes blk.body)) ps) s)) :
    Cover fd I Q (.jump b ps s) :=
  .step (block hb hps hp k)

theorem op {np depth nr nr' : Nat} {term : Term D} {o : D.Op} {args : List (Opnd D)}
    {tys : List D.Ty} {rest : List (Inst D × List D.Ty)} {env : Radix D.Val} {s s' : D.St}
    {vals res : List D.Val}
    (ha : evalOpnds np nr env args = some vals) (ho : D.op o vals s = .Next res s')
    (hl : res.length = tys.length) (hnr : nr + res.length = nr')
    (k : Cover fd I Q (instsExit np depth term rest nr' (bindResults depth (np + nr) res env) s')) :
    Cover fd I Q (instsExit np depth term ((.Op o args, tys) :: rest) nr env s) := by
  have hbeq : Nat.beq res.length tys.length = true := hl ▸ Nat.beq_refl _
  unfold instsExit
  rw [ha]
  dsimp only
  rw [ho]
  dsimp only
  rw [hbeq, hnr]
  exact k

theorem edge {np nr : Nat} {env : Radix D.Val} {s : D.St} {e : Edge D} {vs : List D.Val}
    (ha : evalOpnds np nr env e.args = some vs) (k : Cover fd I Q (.jump e.to vs s)) :
    Cover fd I Q (edgeExit np nr env s e) := by
  unfold edgeExit
  rw [ha]
  exact k

theorem term_jump {np depth nr : Nat} {env : Radix D.Val} {s : D.St} {e : Edge D}
    {vs : List D.Val}
    (ha : evalOpnds np nr env e.args = some vs) (k : Cover fd I Q (.jump e.to vs s)) :
    Cover fd I Q (instsExit np depth (.Jump e) [] nr env s) :=
  edge ha k

theorem term_branch {np depth nr : Nat} {env : Radix D.Val} {s : D.St} {c : Opnd D}
    {t e : Edge D} {bv : Bool} (hc : (evalOpnd np nr env c).bind D.test = some bv)
    (ht : bv = true → Cover fd I Q (edgeExit np nr env s t))
    (he : bv = false → Cover fd I Q (edgeExit np nr env s e)) :
    Cover fd I Q (instsExit np depth (.Branch c t e) [] nr env s) := by
  show Cover fd I Q (termExit np nr env s (.Branch c t e))
  unfold termExit
  dsimp only
  cases hv : evalOpnd np nr env c with
  | none =>
    rw [hv] at hc
    nomatch hc
  | some cv =>
    rw [hv] at hc
    have hb : D.test cv = some bv := hc
    dsimp only
    rw [hb]
    cases bv with
    | true => exact ht rfl
    | false => exact he rfl

theorem term_switch {np depth nr key : Nat} {env : Radix D.Val} {s : D.St} {scrut : Opnd D}
    {tbl : Tree Nat (Edge D)} {dflt e : Edge D}
    (hs : (evalOpnd np nr env scrut).bind D.key = some key)
    (he : (match tbl.getNat key with | some x => x | none => dflt) = e)
    (k : Cover fd I Q (edgeExit np nr env s e)) :
    Cover fd I Q (instsExit np depth (.Switch scrut tbl dflt) [] nr env s) := by
  show Cover fd I Q (termExit np nr env s (.Switch scrut tbl dflt))
  unfold termExit
  dsimp only
  cases hv : evalOpnd np nr env scrut with
  | none =>
    rw [hv] at hs
    nomatch hs
  | some sv =>
    rw [hv] at hs
    have hk : D.key sv = some key := hs
    dsimp only
    rw [hk]
    dsimp only
    rw [he]
    exact k

theorem term_return {np depth nr : Nat} {env : Radix D.Val} {s : D.St} {os : List (Opnd D)}
    {vs : List D.Val} (ha : evalOpnds np nr env os = some vs) (hq : Q vs s) :
    Cover fd I Q (instsExit np depth (.Return os) [] nr env s) := by
  show Cover fd I Q (termExit np nr env s (.Return os))
  unfold termExit
  dsimp only
  rw [ha]
  exact .ret hq

end Cover

/-! ## 4a. Total Correctness -/

/-- A block's exit depends on the function only through its blocks. -/
theorem blockExit_congr {D : Dialect} {fd fd' : Fun D} (hb : fd.blocks = fd'.blocks) (b : Nat)
    (ps : List D.Val) (s : D.St) : blockExit fd b ps s = blockExit fd' b ps s := by
  unfold blockExit
  rw [hb]

/-- So does a cover. -/
theorem Cover.congr {D : Dialect} {fd fd' : Fun D} (hb : fd.blocks = fd'.blocks)
    {I : Nat → List D.Val → D.St → Prop} {Q : List D.Val → D.St → Prop} {e : BlockExit D}
    (h : Cover fd I Q e) : Cover fd' I Q e := by
  induction h with
  | cut hI => exact .cut hI
  | step _ ih => exact .step (blockExit_congr hb _ _ _ ▸ ih)
  | ret hQ => exact .ret hQ

theorem BlockStep.congr {D : Dialect} {fd fd' : Fun D} (hb : fd.blocks = fd'.blocks)
    {I : Nat → List D.Val → D.St → Prop} {Q : List D.Val → D.St → Prop} {b : Nat}
    (h : BlockStep fd I Q b) : BlockStep fd' I Q b :=
  fun ps s hI => blockExit_congr hb b ps s ▸ Cover.congr hb (h ps s hI)

/-- A cover that uses no invariant ends: the evaluator returns, given enough fuel. -/
theorem run_of_cover {D : Dialect} (p : Prog D) (f : FunId) (fd : Fun D)
    (hf : p.funs.get f = some fd) {Q : List D.Val → D.St → Prop} {e : BlockExit D}
    (h : Cover fd (fun _ _ _ => False) Q e) :
    e ≠ .fail ∧ ∃ vs s', Q vs s' ∧ ∃ n, e.Sim p n f (some (.Ret vs s')) := by
  induction h with
  | cut hI => exact hI.elim
  | @step b ps s _ ih =>
    obtain ⟨hne, vs, s', hq, n, hsim⟩ := ih
    refine ⟨nofun, vs, s', hq, n + 1, ?_⟩
    show some (.Ret vs s') = run_block p (n + 1) f b ps s
    have hx := blockExit_sim p n f fd hf b ps s
    revert hne hsim hx
    cases blockExit fd b ps s with
    | jump b' ps' s'' => exact fun _ hsim hx => hsim.trans hx.symm
    | ret vs0 s0 => exact fun _ hsim hx => hsim.trans hx.symm
    | fail => exact fun hne _ _ => absurd rfl hne
  | @ret vs s hQ => exact ⟨nofun, vs, s, hQ, 0, rfl⟩

/-- The total form of `vc_sound`: `run_fun` returns values satisfying `Q` for some fuel. -/
theorem vc_total {D : Dialect} (p : Prog D) (f : FunId) (fd : Fun D)
    (hf : p.funs.get f = some fd) {Q : List D.Val → D.St → Prop}
    (args : List D.Val) (s : D.St) (hargs : args.length = fd.arity)
    (h : Cover fd (fun _ _ _ => False) Q (.jump fd.entry args s)) :
    ∃ n vs s', run_fun p n f args s = some (.Ret vs s') ∧ Q vs s' := by
  obtain ⟨_, vs, s', hq, n, hsim⟩ := run_of_cover p f fd hf h
  refine ⟨n, vs, s', ?_, hq⟩
  change some (Out.Ret vs s') = run_block p n f fd.entry args s at hsim
  cases n with
  | zero => nomatch hsim
  | succ n =>
    have hbeq : Nat.beq args.length fd.arity = true := hargs ▸ Nat.beq_refl _
    rw [run_fun_succ, hf]
    dsimp only
    rw [hbeq]
    exact hsim.symm

/-! ## 5. Cached `Radix` Sizes -/

/-- Every node's cached size is the sum of its children's sizes. -/
def Radix.SizesOk {V : Type u} : Radix V → Prop
  | .empty => True
  | .leaf _ => True
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    sz = ((c0.size + c1.size) + (c2.size + c3.size)) + ((c4.size + c5.size) + (c6.size + c7.size))
        + (((c8.size + c9.size) + (c10.size + c11.size))
          + ((c12.size + c13.size) + (c14.size + c15.size)))
    ∧ SizesOk c0 ∧ SizesOk c1 ∧ SizesOk c2 ∧ SizesOk c3 ∧ SizesOk c4 ∧ SizesOk c5
    ∧ SizesOk c6 ∧ SizesOk c7 ∧ SizesOk c8 ∧ SizesOk c9 ∧ SizesOk c10 ∧ SizesOk c11
    ∧ SizesOk c12 ∧ SizesOk c13 ∧ SizesOk c14 ∧ SizesOk c15

private theorem nibbles (r : Nat) (hr : r < 16) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  omega

private theorem Radix.dispatch16_const {V : Type u} (r : Nat) (hr : r < 16) (a : Radix V) :
    dispatch16 r a a a a a a a a a a a a a a a a = a := by
  rcases nibbles r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private theorem Radix.sizesOk_child {V : Type u} (r : Nat) (hr : r < 16) (sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V)
    (h : (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).SizesOk) :
    (dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).SizesOk ∧
    (dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size ≤ sz := by
  dsimp only [Radix.SizesOk] at h
  obtain ⟨hs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  rcases nibbles r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [dispatch16, dispatch4]
    exact ⟨by assumption, by omega⟩

private theorem Radix.sizesOk_replace {V : Type u} (r : Nat) (hr : r < 16) (sz : Nat)
    (nc c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V)
    (h : (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).SizesOk)
    (hn : nc.SizesOk) :
    (replaceChild16Sz r
      (sz - (dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size + nc.size)
      nc c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).SizesOk ∧
    (replaceChild16Sz r
      (sz - (dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size + nc.size)
      nc c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size =
      sz - (dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size + nc.size := by
  dsimp only [Radix.SizesOk] at h
  obtain ⟨hs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  rcases nibbles r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [dispatch16, dispatch4, replaceChild16Sz, replaceSet4, Radix.SizesOk, Radix.size]
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · dsimp only [Radix.size] at hs ⊢
      omega
    · exact ⟨by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption⟩

/-- Inserting a new key keeps the cached sizes right and adds one. -/
private theorem Radix.size_putDepth_fresh {V : Type u} (v : V) :
    ∀ (d : Nat) (t : Radix V) (idx : Nat), idx < 16 ^ d → Radix.BoundedDepth d t → t.SizesOk →
      t.get idx = none →
      (t.putDepth d idx v).SizesOk ∧ (t.putDepth d idx v).size = t.size + 1
  | 0, t, idx, hi, hbd, _, hn => by
    have h0 : idx = 0 := by rw [Nat.pow_zero] at hi; omega
    subst h0
    cases t with
    | empty => exact ⟨True.intro, rfl⟩
    | leaf w => nomatch hn
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hbd
  | d + 1, t, idx, hi, hbd, hs, hn => by
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    have hq : idx / 16 < 16 ^ d := by rw [Nat.pow_succ] at hi; omega
    -- every case replaces child `idx % 16` of a node with cached size `sz`
    have key : ∀ (sz : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 old : Radix V),
        (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).SizesOk →
        dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 = old →
        Radix.BoundedDepth d old → old.get (idx / 16) = none →
        (replaceChild16Sz (idx % 16) (sz - old.size + (old.putDepth d (idx / 16) v).size)
          (old.putDepth d (idx / 16) v)
          c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).SizesOk ∧
        (replaceChild16Sz (idx % 16) (sz - old.size + (old.putDepth d (idx / 16) v).size)
          (old.putDepth d (idx / 16) v)
          c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).size = sz + 1 := by
      intro sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 old h hold hbd' hn'
      have hchild := Radix.sizesOk_child (idx % 16) hr sz
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 h
      rw [hold] at hchild
      have hnew := Radix.size_putDepth_fresh v d old (idx / 16) hq hbd' hchild.1 hn'
      have hrep := Radix.sizesOk_replace (idx % 16) hr sz (old.putDepth d (idx / 16) v)
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 h hnew.1
      rw [hold] at hrep
      refine ⟨hrep.1, ?_⟩
      rw [hrep.2, hnew.2]
      have hle := hchild.2
      omega
    have hE : (Radix.empty : Radix V).SizesOk := True.intro
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]
      dsimp only
      have k := key 0 .empty .empty .empty .empty .empty .empty .empty .empty
        .empty .empty .empty .empty .empty .empty .empty .empty .empty
        ⟨rfl, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE⟩
        (Radix.dispatch16_const (idx % 16) hr _) (Radix.boundedDepth_empty d) rfl
      have e : 0 - (Radix.empty : Radix V).size + (Radix.putDepth d .empty (idx / 16) v).size =
          (Radix.putDepth d .empty (idx / 16) v).size := Nat.zero_add _
      rw [e] at k
      exact k
    | leaf w =>
      have hL : (Radix.leaf w).SizesOk := True.intro
      have hnode : (Radix.node 1 (.leaf w) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty).SizesOk :=
        ⟨rfl, hL, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE, hE⟩
      rw [Radix.putDepth_succ]
      dsimp only
      cases h0 : Nat.beq (idx % 16) 0 with
      | true =>
        have hr0 : idx % 16 = 0 := Nat.eq_of_beq_eq_true h0
        have hq0 : idx / 16 ≠ 0 := by
          intro hz
          have hidx : idx = 0 := by omega
          rw [hidx] at hn
          nomatch hn
        have hfresh : (Radix.leaf w).get (idx / 16) = none := by
          cases hqq : idx / 16 with
          | zero => exact absurd hqq hq0
          | succ m => rfl
        have k := key 1 (.leaf w) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty (.leaf w)
          hnode (by rw [hr0]; rfl) (by cases d <;> exact True.intro) hfresh
        have e : 1 - (Radix.leaf w).size + (Radix.putDepth d (.leaf w) (idx / 16) v).size =
            (Radix.putDepth d (.leaf w) (idx / 16) v).size := Nat.zero_add _
        rw [e] at k
        exact k
      | false =>
        have hr0 : idx % 16 ≠ 0 := fun hz => by
          rw [hz] at h0
          nomatch h0
        have hold : dispatch16 (idx % 16) (.leaf w) .empty .empty .empty .empty .empty .empty .empty
            .empty .empty .empty .empty .empty .empty .empty .empty = (.empty : Radix V) := by
          rcases nibbles (idx % 16) hr with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · exact absurd h hr0
          all_goals rw [h]; rfl
        have k := key 1 (.leaf w) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty .empty
          hnode hold (Radix.boundedDepth_empty d) rfl
        have e : 1 - (Radix.empty : Radix V).size + (Radix.putDepth d .empty (idx / 16) v).size =
            Nat.add 1 (Radix.putDepth d .empty (idx / 16) v).size := rfl
        rw [e] at k
        exact k
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]
      dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]
      dsimp only
      rw [Radix.get_node_eq] at hn
      exact key sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 _ hs rfl
        (Radix.boundedDepth_dispatch16 d (idx % 16) hr hbd) hn

private theorem Radix.size_ofListDepthAux {V : Type u} (d : Nat) :
    ∀ (xs : List V) (i : Nat) (acc : Radix V), i + xs.length ≤ 16 ^ d →
      Radix.BoundedDepth d acc → acc.SizesOk → (∀ j, i ≤ j → acc.get j = none) →
      (Radix.ofListDepthAux d xs i acc).size = acc.size + xs.length
  | [], _, _, _, _, _, _ => rfl
  | x :: rest, i, acc, hb, hbd, hs, hnone => by
    have hi : i < 16 ^ d := by rw [List.length_cons] at hb; omega
    have hb' : i + 1 + rest.length ≤ 16 ^ d := by rw [List.length_cons] at hb; omega
    have hput := Radix.size_putDepth_fresh x d acc i hi hbd hs (hnone i (Nat.le_refl i))
    have hnone' : ∀ j, i + 1 ≤ j → (acc.putDepth d i x).get j = none := by
      intro j hj
      rw [Radix.get_putDepth_ne d acc i j x hbd hi (by omega)]
      exact hnone j (by omega)
    have h := Radix.size_ofListDepthAux d rest (i + 1) (acc.putDepth d i x) hb'
      (Radix.boundedDepth_putDepth d acc i x hbd) hput.1 hnone'
    show (Radix.ofListDepthAux d rest (i + 1) (acc.putDepth d i x)).size =
      acc.size + (rest.length + 1)
    rw [h, hput.2]
    omega

theorem Radix.size_ofList {V : Type u} (xs : List V) : (Radix.ofList xs).size = xs.length := by
  have h := Radix.size_ofListDepthAux (Radix.depthFor xs.length) xs 0 .empty
    (by rw [Nat.zero_add]; exact Radix.le_pow_depthFor _) (Radix.boundedDepth_empty _)
    True.intro (fun _ _ => rfl)
  show (Radix.ofListDepthAux (Radix.depthFor xs.length) xs 0 .empty).size = xs.length
  rw [h]
  exact Nat.zero_add _

/-! ## 6. `&[u32]` Arguments -/

/-- The element tree of a `&[u32]` value. -/
def u32Radix (xs : List UInt32) : ValRadix :=
  ValRadix.ofRadix (Radix.ofList (xs.map fun u => Val.Word .W32 u.toNat))

/-- The Core0 value of a `&[u32]` argument. -/
def encU32s (xs : List UInt32) : Val :=
  .Arr (u32Radix xs)

theorem listNth_map {α β : Type} (g : α → β) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), listNth (xs.map g) i = some (g (xs[i]'hi))
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, hi => listNth_map g rest i (Nat.lt_of_succ_lt_succ hi)

theorem size_u32Radix (xs : List UInt32) : (u32Radix xs).size = xs.length := by
  have h : ∀ t : Radix Val, (ValRadix.ofRadix t).size = t.size := fun t => by cases t <;> rfl
  unfold u32Radix
  rw [h, Radix.size_ofList, List.length_map]

theorem get_u32Radix (xs : List UInt32) (i : Nat) (hi : i < xs.length) :
    (u32Radix xs).get i = some (.Word .W32 (xs[i]'hi).toNat) := by
  unfold u32Radix
  rw [ValRadix.get_eq_toRadix, ValRadix.toRadix_ofRadix, Radix.get_ofList,
    listNth_map _ xs i hi]

/-- Read `k` `u32` words from index `i` of an element tree. -/
def decU32Elems (r : ValRadix) : Nat → Nat → Option (List UInt32)
  | _, 0 => some []
  | i, k + 1 =>
    match r.get i with
    | some (.Word .W32 x) =>
      match natBlt x W.W32.modulus, decU32Elems r (i + 1) k with
      | true, some xs => some (UInt32.ofNat x :: xs)
      | _, _ => none
    | _ => none

/-- Read a Core0 value back as a `&[u32]` argument. -/
def decU32s : Val → Option (List UInt32)
  | .Arr r => decU32Elems r 0 r.size
  | _ => none

private theorem decU32Elems_of_get (r : ValRadix) :
    ∀ (ys : List UInt32) (i : Nat),
      (∀ (k : Nat) (hk : k < ys.length), r.get (i + k) = some (.Word .W32 (ys[k]'hk).toNat)) →
      decU32Elems r i ys.length = some ys
  | [], _, _ => rfl
  | y :: ys, i, h => by
    have h0 : r.get i = some (.Word .W32 y.toNat) := h 0 (Nat.succ_pos _)
    have hrest : decU32Elems r (i + 1) ys.length = some ys := by
      refine decU32Elems_of_get r ys (i + 1) (fun k hk => ?_)
      rw [Nat.add_assoc, Nat.add_comm 1 k]
      exact h (k + 1) (Nat.succ_lt_succ hk)
    have hlt : natBlt y.toNat W.W32.modulus = true := natBlt_eq_true.mpr y.toNat_lt
    show decU32Elems r i (ys.length + 1) = some (y :: ys)
    unfold decU32Elems
    rw [h0]
    dsimp only
    rw [hlt, hrest]
    dsimp only
    rw [UInt32.ofNat_toNat]

theorem decU32s_encU32s (xs : List UInt32) : decU32s (encU32s xs) = some xs := by
  show decU32Elems (u32Radix xs) 0 (u32Radix xs).size = some xs
  rw [size_u32Radix]
  refine decU32Elems_of_get (u32Radix xs) xs 0 (fun k hk => ?_)
  rw [Nat.zero_add]
  exact get_u32Radix xs k hk

/-! ## 7. Core Operations -/

theorem coreStepOp_len_encU32s (X : Exts) (t : SurfTag) (xs : List UInt32) (s : CoreTrace)
    (h : xs.length < W.W64.modulus) :
    coreStepOp X ⟨.Len, t⟩ [encU32s xs] s = .Next [.Word .W64 xs.length] s := by
  show Step.Next [Val.Word .W64 ((u32Radix xs).size % W.W64.modulus)] s = _
  rw [size_u32Radix, Nat.mod_eq_of_lt h]

theorem coreStepOp_index_encU32s (X : Exts) (t : SurfTag) (xs : List UInt32) (i : Nat)
    (s : CoreTrace) (hi : i < xs.length) :
    coreStepOp X ⟨.Index, t⟩ [encU32s xs, .Word .W64 i] s =
      .Next [.Word .W32 (xs[i]'hi).toNat] s := by
  have hb : natBlt i (u32Radix xs).size = true := by
    rw [size_u32Radix]; exact natBlt_eq_true.mpr hi
  unfold coreStepOp encU32s
  dsimp only
  rw [hb, get_u32Radix xs i hi]
  rfl

theorem coreStepOp_widen32 (X : Exts) (t : SurfTag) (x : Nat) (s : CoreTrace)
    (h : x < W.W32.modulus) :
    coreStepOp X ⟨.Widen .U .W32 .W64, t⟩ [.Word .W32 x] s = .Next [.Word .W64 x] s := by
  show Step.Next [Val.Word .W64 (x % W.W32.modulus)] s = _
  rw [Nat.mod_eq_of_lt h]

theorem coreStepOp_wrapAdd64 (X : Exts) (t : SurfTag) (pk : PrimKey) (x y : Nat) (s : CoreTrace) :
    coreStepOp X ⟨.Wrap .Add .W64 pk, t⟩ [.Word .W64 x, .Word .W64 y] s =
      .Next [.Word .W64 ((x + y) % W.W64.modulus)] s := by
  rw [Nat.add_mod]
  rfl

theorem coreStepOp_chkAdd64 (X : Exts) (t : SurfTag) (x y : Nat) (s : CoreTrace)
    (h : x + y < W.W64.modulus) :
    coreStepOp X ⟨.Chk .Add .U .W64, t⟩ [.Word .W64 x, .Word .W64 y] s =
      .Next [.Word .W64 (x + y)] s := by
  have hx : x < W.W64.modulus := Nat.lt_of_le_of_lt (Nat.le_add_right x y) h
  have hy : y < W.W64.modulus := Nat.lt_of_le_of_lt (Nat.le_add_left y x) h
  show (if natBlt (x % W.W64.modulus + y % W.W64.modulus) W.W64.modulus then
      Step.Next [Val.Word .W64 (x % W.W64.modulus + y % W.W64.modulus)] s
    else Step.Trap .Overflow) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, natBlt_eq_true.mpr h]
  rfl

theorem coreStepOp_ltU64 (X : Exts) (t : SurfTag) (x y : Nat) (s : CoreTrace)
    (hx : x < W.W64.modulus) (hy : y < W.W64.modulus) :
    coreStepOp X ⟨.Cmp .Lt .U .W64, t⟩ [.Word .W64 x, .Word .W64 y] s =
      .Next [.Bool (natBlt x y)] s := by
  show Step.Next [Val.Bool (natBlt (x % W.W64.modulus) (y % W.W64.modulus))] s = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ## 8. Contract Clauses -/

/-- Meaning of the ghost constants that clauses call (`#[kernel]` bindings), by `ExtRef`. -/
abbrev SpecEnv : Type := ExtRef → List Val → Option Val

/-- The operator part of `evalPreExpr` (`evalPreExpr_op` keeps the two equal). -/
def specOp : SpecOp → List SpecVal → Option SpecVal
  | .IntAdd, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.int (a + b))
    | _, _ => none
  | .IntSub, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.int (a - b))
    | _, _ => none
  | .IntMul, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.int (a * b))
    | _, _ => none
  | .IntTDiv, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => if decide (b = 0) then none else some (.int (Int.tdiv a b))
    | _, _ => none
  | .IntTMod, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => if decide (b = 0) then none else some (.int (Int.tmod a b))
    | _, _ => none
  | .IntEDiv, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => if decide (b = 0) then none else some (.int (Int.ediv a b))
    | _, _ => none
  | .IntEMod, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => if decide (b = 0) then none else some (.int (Int.emod a b))
    | _, _ => none
  | .IntNeg, [v1] =>
    match specValToInt v1 with
    | some a => some (.int (-a))
    | none => none
  | .Lt, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.prop (decide (a < b)))
    | _, _ => none
  | .Le, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.prop (decide (a ≤ b)))
    | _, _ => none
  | .Eq, [.prop a, .prop b] => some (.prop (Bool.beq a b))
  | .Eq, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.prop (decide (a = b)))
    | _, _ =>
      match specValToCore v1, specValToCore v2 with
      | some c1, some c2 => some (.prop (valSpecBeq c1 c2))
      | _, _ => none
  | .Ne, [.prop a, .prop b] => some (.prop (!(Bool.beq a b)))
  | .Ne, [v1, v2] =>
    match specValToInt v1, specValToInt v2 with
    | some a, some b => some (.prop (decide (a ≠ b)))
    | _, _ =>
      match specValToCore v1, specValToCore v2 with
      | some c1, some c2 => some (.prop (!(valSpecBeq c1 c2)))
      | _, _ => none
  | .And, [.prop a, .prop b] => some (.prop (a && b))
  | .Or, [.prop a, .prop b] => some (.prop (a || b))
  | .Not, [.prop a] => some (.prop (!a))
  | .Implies, [.prop a, .prop b] => some (.prop ((!a) || b))
  | .Iff, [.prop a, .prop b] => some (.prop (Bool.beq a b))
  | .WordOp cop, argSvs =>
    match specValsToCore argSvs with
    | none => none
    | some coreArgs =>
      match coreStepOp { eval := fun _ _ => none } { op := cop, tag := .AggMake } coreArgs [] with
      | .Next [rv] _ => some (valToSpecVal rv)
      | _ => none
  | .FreshTok, _ => some (.prop true)
  | _, _ => none

theorem evalPreExpr_op (args : Radix Val) (numArgs : Nat) (o : SpecOp) (es : CoreExprs) :
    evalPreExpr args numArgs (.Op o es) =
      (match evalPreExprs args numArgs es with
       | none => none
       | some svs => specOp o svs) := by
  rfl

mutual

/-- Value of a clause expression. `vars` are the values `Param k` names (the block parameters
    at a loop head, the arguments in `requires` and `ensures`), `olds` the entry arguments,
    `res` the returned values. `Result k` names the single returned value. -/
def evalSpec (env : SpecEnv) (olds vars res : List Val) : CoreExpr → Option SpecVal
  | .Val (.Param k) => (vars[k]?).map valToSpecVal
  | .Val (.Res _) => none
  | .Val (.Lit v) => some (valToSpecVal v)
  | .Old k => (olds[k]?).map valToSpecVal
  | .Result _ =>
    match res with
    | [v] => some (valToSpecVal v)
    | _ => none
  | .Call g es =>
    match evalSpecs env olds vars res es with
    | none => none
    | some svs =>
      match specValsToCore svs with
      | none => none
      | some cargs => (env g cargs).map valToSpecVal
  | .Op o es =>
    match evalSpecs env olds vars res es with
    | none => none
    | some svs => specOp o svs

def evalSpecs (env : SpecEnv) (olds vars res : List Val) : CoreExprs → Option (List SpecVal)
  | .nil => some []
  | .cons e es =>
    match evalSpec env olds vars res e with
    | none => none
    | some v =>
      match evalSpecs env olds vars res es with
      | none => none
      | some svs => some (v :: svs)

end

/-- All the clauses are true. -/
def Holds (env : SpecEnv) (olds vars res : List Val) : List Clause → Prop
  | [] => True
  | c :: cs => evalSpec env olds vars res c.expr = some (.prop true) ∧ Holds env olds vars res cs

/-- The invariant and framed clauses of the loop head at block `b`. -/
def loopClauses {Wo : Oracle} {X : Exts} (fd : Fun (CoreD Wo X)) (b : Nat) : List Clause :=
  match fd.spec.heads.getNat b with
  | some h => h.inv ++ h.framed
  | none => []

section Clauses

variable {env : SpecEnv} {olds vars res : List Val}

theorem evalSpec_param {k : Nat} {v : Val} (h : vars[k]? = some v) :
    evalSpec env olds vars res (.Val (.Param k)) = some (valToSpecVal v) := by
  unfold evalSpec
  rw [h]
  rfl

theorem evalSpec_param_word {k : Nat} {w : W} {x : Nat} (h : vars[k]? = some (.Word w x))
    (hx : x < w.modulus) :
    evalSpec env olds vars res (.Val (.Param k)) = some (.word w x) := by
  rw [evalSpec_param h]
  show some (SpecVal.word w (x % w.modulus)) = _
  rw [Nat.mod_eq_of_lt hx]

theorem evalSpec_result_word {k : Nat} {w : W} {x : Nat} (hx : x < w.modulus) :
    evalSpec env olds vars [.Word w x] (.Result k) = some (.word w x) := by
  show some (SpecVal.word w (x % w.modulus)) = _
  rw [Nat.mod_eq_of_lt hx]

theorem evalSpecs_one {a : CoreExpr} {va : SpecVal} (ha : evalSpec env olds vars res a = some va) :
    evalSpecs env olds vars res (.cons a .nil) = some [va] := by
  unfold evalSpecs
  rw [ha]
  rfl

theorem evalSpecs_two {a b : CoreExpr} {va vb : SpecVal}
    (ha : evalSpec env olds vars res a = some va) (hb : evalSpec env olds vars res b = some vb) :
    evalSpecs env olds vars res (.cons a (.cons b .nil)) = some [va, vb] := by
  unfold evalSpecs
  rw [ha, evalSpecs_one hb]

theorem evalSpec_op {o : SpecOp} {es : CoreExprs} {svs : List SpecVal}
    (h : evalSpecs env olds vars res es = some svs) :
    evalSpec env olds vars res (.Op o es) = specOp o svs := by
  unfold evalSpec
  rw [h]

/-- A call of a ghost constant whose value is a word. -/
theorem evalSpec_call_word {g : ExtRef} {es : CoreExprs} {svs : List SpecVal} {cargs : List Val}
    {w : W} {x : Nat}
    (he : evalSpecs env olds vars res es = some svs) (ha : specValsToCore svs = some cargs)
    (hg : env g cargs = some (.Word w x)) (hx : x < w.modulus) :
    evalSpec env olds vars res (.Call g es) = some (.word w x) := by
  unfold evalSpec
  rw [he]
  dsimp only
  rw [ha]
  dsimp only
  rw [hg]
  show some (SpecVal.word w (x % w.modulus)) = _
  rw [Nat.mod_eq_of_lt hx]

/-- `xs.len()` of a `&[u32]` parameter. -/
theorem evalSpec_len {k : Nat} {xs : List UInt32} (h : vars[k]? = some (encU32s xs))
    (hn : xs.length < W.W64.modulus) :
    evalSpec env olds vars res (.Op (.WordOp .Len) (.cons (.Val (.Param k)) .nil)) =
      some (.word .W64 xs.length) := by
  have hp : evalSpec env olds vars res (.Val (.Param k)) = some (.core (encU32s xs)) := by
    rw [evalSpec_param h]
    rfl
  rw [evalSpec_op (evalSpecs_one hp)]
  show (match coreStepOp { eval := fun _ _ => none } { op := .Len, tag := .AggMake }
      [encU32s xs] [] with
    | .Next [rv] _ => some (valToSpecVal rv)
    | _ => none) = _
  rw [coreStepOp_len_encU32s _ _ xs [] hn]
  show some (SpecVal.word .W64 (xs.length % W.W64.modulus)) = _
  rw [Nat.mod_eq_of_lt hn]

theorem evalSpec_le_iff {a b : CoreExpr} {w1 w2 : W} {x y : Nat}
    (ha : evalSpec env olds vars res a = some (.word w1 x))
    (hb : evalSpec env olds vars res b = some (.word w2 y))
    (hx : x < w1.modulus) (hy : y < w2.modulus) :
    evalSpec env olds vars res (.Op .Le (.cons a (.cons b .nil))) = some (.prop true) ↔
      x ≤ y := by
  have h : evalSpec env olds vars res (.Op .Le (.cons a (.cons b .nil))) =
      some (.prop (decide (Int.ofNat (x % w1.modulus) ≤ Int.ofNat (y % w2.modulus)))) := by
    rw [evalSpec_op (evalSpecs_two ha hb)]
    rfl
  rw [h, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  constructor
  · intro ht
    exact Int.ofNat_le.mp (of_decide_eq_true (SpecVal.prop.inj (Option.some.inj ht)))
  · intro hle
    rw [decide_eq_true (show Int.ofNat x ≤ Int.ofNat y from Int.ofNat_le.mpr hle)]

theorem evalSpec_eq_iff {a b : CoreExpr} {w1 w2 : W} {x y : Nat}
    (ha : evalSpec env olds vars res a = some (.word w1 x))
    (hb : evalSpec env olds vars res b = some (.word w2 y))
    (hx : x < w1.modulus) (hy : y < w2.modulus) :
    evalSpec env olds vars res (.Op .Eq (.cons a (.cons b .nil))) = some (.prop true) ↔
      x = y := by
  have h : evalSpec env olds vars res (.Op .Eq (.cons a (.cons b .nil))) =
      some (.prop (decide (Int.ofNat (x % w1.modulus) = Int.ofNat (y % w2.modulus)))) := by
    rw [evalSpec_op (evalSpecs_two ha hb)]
    rfl
  rw [h, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  constructor
  · intro ht
    exact Int.ofNat.inj (of_decide_eq_true (SpecVal.prop.inj (Option.some.inj ht)))
  · intro he
    rw [decide_eq_true (congrArg Int.ofNat he)]

end Clauses

end
end Pcb
