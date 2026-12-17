/-
  pcb/lean/Model.lean
  Tactile Core Calculus (L2 `pcb`): Readable Proof Model Types (`Outcome`, `Obs`, `ObsSafe`,
  `ObsPost`), Per-Construct `translate_*` Lemmas, `Nat.rec` Loop & SCC Recursors,
  Model Link (`core_eq`, `core_eq_safe`), and Requirement Safety (`core_eq_safe_req`).:


  - `Outcome T`: model return carrier for `trap`-capable functions (`ok`, `trap`), with
    `traps`, `trap_site`, `trap_kind`, and fuel monotonicity lemmas for all 4 partiality rows.
  - `ObsSafe`, `ObsPost`, `Obs`: two-part proof-irrelevant obligation carriers (`Prop`) so
    `NoTrap` facts depend only on `ObsSafe` while `ObsPost` stays independent.
  - `TagLinks` (`TagLinksFwdUpTo` + `TagLinksBwdAt`): bidirectional Core₀ ↔ model equivalence
    carrying non-stuckness, non-exhaustion, and sub-call requirement safety.
  - Per-construct `translate_*` lemmas covering every Core operation (total, checked-safe,
    checked-trap, and generic userland `Ext`), direct/indirect/extern/tail calls, `Return`,
    `Trap` / `unreachable`, `Jump` (`let`-bound joins & single-predecessor inlining),
    `Branch` (path-sensitive), `Switch`, loop heads (with framed invariants), and `Nat.rec`
    SCC recursors (both measure-bounded `decreases` and fuel-indexed `div`).
  - `core_eq_model`, `core_eq`, `core_eq_safe_model`, `core_eq_safe`, and `core_eq_safe_req`
    (delivering `safe_req p f a s` from `core_eq` / `core_eq_safe` via `safe_req_iff`).

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/

import pcb.lean.Sim

namespace Pcb
noncomputable section

/-! ## 1. `Outcome` & Fuel-Indexed Monotonicity -/

/-- Outcome of a `trap`-capable function's proof model. -/
inductive Outcome (T : Type u) : Type u where
  | ok   : T → Outcome T
  | trap : TrapCode → Outcome T
  deriving DecidableEq, Repr

/-- Whether an `Outcome` trapped (`!g(args).traps()` obligation at `trap` call sites). -/
@[inline] def Outcome.traps {T : Type u} : Outcome T → Bool
  | .ok _ => false
  | .trap _ => true

/-- Whether an `Outcome` returned normally. -/
@[inline] def Outcome.isOk {T : Type u} : Outcome T → Bool
  | .ok _ => true
  | .trap _ => false

/-- Extract the `TrapCode` of a trapped `Outcome`. -/
@[inline] def Outcome.trap_code {T : Type u} : Outcome T → Option TrapCode
  | .ok _ => none
  | .trap c => some c

/-- Extract the site index of a trapped `Outcome` (`f(x).trap_site() != Some(s)`). -/
@[inline] def Outcome.trap_site {T : Type u} : Outcome T → Option Nat
  | .ok _ => none
  | .trap c => some c.site

/-- Extract the `TrapKind` of a trapped `Outcome`. -/
@[inline] def Outcome.trap_kind {T : Type u} : Outcome T → Option TrapKind
  | .ok _ => none
  | .trap c => some c.kind

/-- Functorial map over `Outcome`. -/
@[inline] def Outcome.map {A : Type u} {B : Type v} (f : A → B) : Outcome A → Outcome B
  | .ok a => .ok (f a)
  | .trap c => .trap c

/-- Monadic bind propagating `Outcome.trap`. -/
@[inline] def Outcome.bind {A : Type u} {B : Type v} (x : Outcome A) (f : A → Outcome B) : Outcome B :=
  match x with
  | .ok a => f a
  | .trap c => .trap c

@[simp] theorem Outcome.traps_ok {T : Type u} (v : T) : (Outcome.ok v).traps = false := rfl
@[simp] theorem Outcome.traps_trap {T : Type u} (c : TrapCode) : (Outcome.trap (T := T) c).traps = true := rfl

theorem Outcome.traps_eq_false_iff {T : Type u} (o : Outcome T) :
    o.traps = false ↔ ∃ v : T, o = .ok v := by
  cases o with
  | ok v => exact ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩
  | trap _ =>
    constructor
    · intro h; nomatch h
    · rintro ⟨_, h⟩; nomatch h

theorem Outcome.trap_site_ne_some_iff {T : Type u} (o : Outcome T) (s : Nat) :
    o.trap_site ≠ some s ↔ ∀ c : TrapCode, o = .trap c → c.site ≠ s := by
  cases o with
  | ok _ =>
    simp [Outcome.trap_site]
  | trap c =>
    simp only [Outcome.trap_site, ne_eq, Option.some.injEq]
    constructor
    · intro hNe c' hEq
      injection hEq with hC
      subst hC; exact hNe
    · intro hAll
      exact hAll c rfl

/-- Fuel monotonicity for fuel-indexed model computations (`Nat → Option α`):
    more fuel never alters a finished model result. -/
def FuelMono {α : Type u} (m : Nat → Option α) : Prop :=
  ∀ {k1 k2 : Nat}, k1 ≤ k2 → ∀ {v : α}, m k1 = some v → m k2 = some v

/-- Monotonicity Lemma 1: pure/constant fuel-independent computation. -/
theorem fuelMono_const {α : Type u} (res : Option α) :
    FuelMono (fun _ => res) := by
  intro _ _ _ _ h
  exact h

/-- Monotonicity Lemma 2: sequential bind of fuel-indexed computations. -/
theorem fuelMono_bind {α : Type u} {β : Type v}
    {m1 : Nat → Option α} {m2 : α → Nat → Option β}
    (h1 : FuelMono m1) (h2 : ∀ a, FuelMono (m2 a)) :
    FuelMono (fun k => match m1 k with | none => none | some a => m2 a k) := by
  intro k1 k2 hle b hEq
  dsimp only at hEq ⊢
  cases hm1 : m1 k1 with
  | none => rw [hm1] at hEq; nomatch hEq
  | some a =>
    rw [hm1] at hEq
    rw [h1 hle hm1]
    exact h2 a hle hEq

/-- Monotonicity Lemma 3: conditional branching of fuel-indexed computations. -/
theorem fuelMono_branch {α : Type u} (cond : Bool)
    {mT mF : Nat → Option α} (hT : FuelMono mT) (hF : FuelMono mF) :
    FuelMono (fun k => match cond with | true => mT k | false => mF k) := by
  cases cond with
  | true => exact hT
  | false => exact hF

/-- Determinism of any `FuelMono` model computation across arbitrary fuel bounds. -/
theorem fuelMono_det {α : Type u} {m : Nat → Option α} (hMono : FuelMono m)
    {k1 k2 : Nat} {v1 v2 : α}
    (h1 : m k1 = some v1) (h2 : m k2 = some v2) : v1 = v2 := by
  have hm1 := hMono (Nat.le_add_right k1 k2) h1
  have hm2 := hMono (Nat.le_add_left k2 k1) h2
  rw [hm1] at hm2
  injection hm2

/-! ## 2. Two-Part Proof-Irrelevant Obligations: `ObsSafe`, `ObsPost`, `Obs` -/

/-- Safety half of `f::Obs`: every obligation except return `ensures` (checked ops, call `requires`,
    `!g(args).traps()`, `unreachable()`, loop invariants and measures). -/
structure ObsSafe (SafeP : Prop) : Prop where
  proof : SafeP

/-- Postcondition half of `f::Obs`: return `ensures` obligations. -/
structure ObsPost (PostP : Prop) : Prop where
  proof : PostP

/-- Two-part internal obligation bundle `f::Obs`.
    Lives in `Prop`, so any two witnesses are definitionally equal by proof irrelevance. -/
structure Obs (SafeP PostP : Prop) : Prop where
  safe : ObsSafe SafeP
  post : ObsPost PostP

/-- Proof irrelevance for `Obs`: any function of `Obs` produces identical values for any two proofs. -/
theorem obs_irrel {SafeP PostP : Prop} {R : Type u}
    (f : Obs SafeP PostP → R) (o1 o2 : Obs SafeP PostP) : f o1 = f o2 := rfl

theorem obsSafe_irrel {SafeP : Prop} {R : Type u}
    (f : ObsSafe SafeP → R) (o1 o2 : ObsSafe SafeP) : f o1 = f o2 := rfl

/-! ## 3. Uniform Core Model Computations & All Four Partiality Shapes -/

/-- Result of a Core₀ model run over encoded Core values and world trace. -/
abbrev CoreModelRes : Type := Outcome (List Val × CoreTrace)

/-- Fuel-indexed Core₀ model computation (`none` = out of model fuel). -/
abbrev CoreModelComp : Type := Nat → Option CoreModelRes

/-- Row 1: total, trap-free model `X → T`. -/
@[inline] def modelOfTotal (f : List Val → CoreTrace → List Val × CoreTrace)
    (args : List Val) (tr : CoreTrace) : CoreModelComp :=
  fun _ => some (.ok (f args tr))

/-- Row 2: `trap`, non-`div` model `X → Outcome T`. -/
@[inline] def modelOfTrap (f : List Val → CoreTrace → CoreModelRes)
    (args : List Val) (tr : CoreTrace) : CoreModelComp :=
  fun _ => some (f args tr)

/-- Row 3: `div`, trap-free model `Nat → X → Option T`. -/
@[inline] def modelOfDiv (f : Nat → List Val → CoreTrace → Option (List Val × CoreTrace))
    (args : List Val) (tr : CoreTrace) : CoreModelComp :=
  fun k =>
    match f k args tr with
    | none => none
    | some res => some (.ok res)

/-- Row 4: `div` and `trap` model `Nat → X → Option (Outcome T)`. -/
@[inline] def modelOfDivTrap (f : Nat → List Val → CoreTrace → Option CoreModelRes)
    (args : List Val) (tr : CoreTrace) : CoreModelComp :=
  fun k => f k args tr

theorem fuelMono_modelOfTotal (f : List Val → CoreTrace → List Val × CoreTrace)
    (args : List Val) (tr : CoreTrace) :
    FuelMono (modelOfTotal f args tr) :=
  fuelMono_const _

theorem fuelMono_modelOfTrap (f : List Val → CoreTrace → CoreModelRes)
    (args : List Val) (tr : CoreTrace) :
    FuelMono (modelOfTrap f args tr) :=
  fuelMono_const _

theorem fuelMono_modelOfDiv {f : Nat → List Val → CoreTrace → Option (List Val × CoreTrace)}
    {args : List Val} {tr : CoreTrace}
    (hf : FuelMono (fun k => f k args tr)) :
    FuelMono (modelOfDiv f args tr) := by
  intro k1 k2 hle v h1
  unfold modelOfDiv at h1 ⊢
  cases hfk1 : f k1 args tr with
  | none => rw [hfk1] at h1; nomatch h1
  | some r =>
    rw [hfk1] at h1
    have hfk2 : f k2 args tr = some r := hf hle hfk1
    rw [hfk2]
    exact h1

/-- Sequential `Outcome` bind on `CoreModelComp` computations. -/
def modelSeq (m1 : CoreModelComp) (m2 : List Val → CoreTrace → CoreModelComp) : CoreModelComp :=
  fun k =>
    match m1 k with
    | none => none
    | some (.trap code) => some (.trap code)
    | some (.ok (resVals, s')) => m2 resVals s' k

/-- One-tick delayed `CoreModelComp` for fuel-indexed (`div`) loop back-edges and recursive calls. -/
def modelDelay (m : CoreModelComp) : CoreModelComp
  | 0 => none
  | k + 1 => m k

theorem fuelMono_modelDelay {m : CoreModelComp} (hm : FuelMono m) :
    FuelMono (modelDelay m) := by
  intro k1 k2 hle v h1
  cases k1 with
  | zero => nomatch h1
  | succ k1' =>
    cases k2 with
    | zero => nomatch hle
    | succ k2' =>
      exact hm (Nat.le_of_succ_le_succ hle) h1

/-- Trap-free predicate on a `CoreModelComp`: no fuel bound yields `Outcome.trap`. -/
def ModelTrapFree (m : CoreModelComp) : Prop :=
  ∀ (k : Nat) (code : TrapCode), m k ≠ some (.trap code)

theorem modelOfTotal_trapFree (f : List Val → CoreTrace → List Val × CoreTrace)
    (args : List Val) (tr : CoreTrace) :
    ModelTrapFree (modelOfTotal f args tr) := by
  intro _ _ h; nomatch h

theorem modelOfDiv_trapFree (f : Nat → List Val → CoreTrace → Option (List Val × CoreTrace))
    (args : List Val) (tr : CoreTrace) :
    ModelTrapFree (modelOfDiv f args tr) := by
  intro k _ h
  unfold modelOfDiv at h
  cases hfk : f k args tr with
  | none => rw [hfk] at h; nomatch h
  | some _ => rw [hfk] at h; nomatch h

/-- Typed encoding/decoding bridge between statement-level domain `α` (e.g. `UInt64 × Seq Val`)
    and Core runtime `List Val` (`word_view`). -/
structure ValCodec (α : Type) : Type where
  enc : α → List Val
  dec : List Val → Option α
  dec_enc : ∀ x : α, dec (enc x) = some x

/-! ## 4. Non-Exhaustion of `CoreD` -/

private theorem evalChkBin_ne_exhausted (b : Bin) (sg : Sg) (w : W) (x y : Nat) (s : CoreTrace) :
    evalChkBin b sg w x y .Stuck s ≠ .Exhausted := by
  dsimp only [evalChkBin]
  repeat' split
  all_goals (intro h; cases h)

/-- No Core operation ever produces `.Exhausted` (stack exhaustion exists only at `a64.phys`). -/
theorem coreStepOp_ne_exhausted (X : Exts) (tagged : Tagged) (args : List Val) (s : CoreTrace) :
    coreStepOp X tagged args s ≠ .Exhausted := by
  dsimp only [coreStepOp]
  repeat' split
  all_goals
    first
    | exact evalChkBin_ne_exhausted _ _ _ _ _ _
    | (intro h; cases h)

/-! ## 5. Bidirectional Core₀ ↔ Model Link (`TagLinks`) -/

/-- Forward half of `TagLinks` at Core fuel `n`:
    Core₀ is neither `Stuck` nor `Exhausted`, satisfies sub-call requirements, and any finished
    Core₀ outcome is matched by the model `m` at some model fuel `k`. -/
structure TagLinksFwdAt {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (n : Nat) (tag : RunTag (CoreD Wo X)) (m : CoreModelComp) : Prop where
  not_stuck     : runCore p n tag ≠ some .Stuck
  not_exhausted : runCore p n tag ≠ some .Exhausted
  subcalls_safe : subcallsReqCore p (progReq p) n tag
  fwd_ret       : ∀ res tr', runCore p n tag = some (.Ret res tr') → ∃ k, m k = some (.ok (res, tr'))
  fwd_trap      : ∀ code, runCore p n tag = some (.Trapped code) → ∃ k, m k = some (.trap code)

/-- Backward half of `TagLinks` at model fuel `k`:
    any finished model result `m k = some ...` is computed by Core₀ at some Core fuel `n`. -/
structure TagLinksBwdAt {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (k : Nat) (tag : RunTag (CoreD Wo X)) (m : CoreModelComp) : Prop where
  bwd_ret  : ∀ res tr', m k = some (.ok (res, tr')) → ∃ n, runCore p n tag = some (.Ret res tr')
  bwd_trap : ∀ code, m k = some (.trap code) → ∃ n, runCore p n tag = some (.Trapped code)

/-- Complete bidirectional link between a Core₀ execution point `tag` and model computation `m`
    ("The link theorem `f.core_eq`"):
    1. `m` is fuel-monotonic (`FuelMono m`);
    2. Core₀ never gets `Stuck` or `Exhausted`, and every reached sub-call meets its `requires`;
    3. Every finished Core₀ run matches `m`;
    4. Every finished model result is produced by Core₀ at some fuel. -/
structure TagLinks {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (tag : RunTag (CoreD Wo X)) (m : CoreModelComp) : Prop where
  mono : FuelMono m
  fwd  : ∀ n : Nat, TagLinksFwdAt p n tag m
  bwd  : ∀ k : Nat, TagLinksBwdAt p k tag m

theorem TagLinksFwdAt.zero {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (tag : RunTag (CoreD Wo X)) (m : CoreModelComp) :
    TagLinksFwdAt p 0 tag m where
  not_stuck     := by simp
  not_exhausted := by simp
  subcalls_safe := trivial
  fwd_ret       := fun _ _ h => nomatch h
  fwd_trap      := fun _ h => nomatch h

/-! ## 6. Per-Construct `translate_*` Lemmas -/

/-! ### 6.1 Terminators (`Return`, `Trap`, `Unreachable`, `Jump`, `Branch`, `Switch`, `TailCall`) -/

/-- `translate_return`: a `Term.Return` terminator evaluates its return operands and returns `.ok`. -/
theorem translate_return {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (retOpnds : List (Opnd (CoreD Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {retVals : List Val}
    (hEv : evalOpnds np nr env retOpnds = some retVals) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .Return retOpnds }
        atIdx np nr d env [] s)
      (fun _ => some (.ok (retVals, s))) where
  mono := fuelMono_const _
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hRun :
          runCore p (n' + 1)
            (.insts f fd b { params := params, body := body, term := .Return retOpnds }
              atIdx np nr d env [] s) = some (.Ret retVals s) := by
        change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_return, hEv]
      refine ⟨by rw [hRun]; simp, by rw [hRun]; simp, ?_, ?_, ?_⟩
      · simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep]
      · intro res tr' hEq
        rw [hRun] at hEq; injection hEq with hEq'
        injection hEq' with h1 h2
        subst h1; subst h2
        exact ⟨0, rfl⟩
      · intro code hEq
        rw [hRun] at hEq; nomatch hEq
  bwd := fun _ =>
    { bwd_ret := fun res tr' hEq => by
        injection hEq with hOk
        injection hOk with hPair
        injection hPair with h1 h2
        subst h1; subst h2
        refine ⟨1, ?_⟩
        change run_insts p 1 f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_return, hEv]
      bwd_trap := fun _ hEq => nomatch hEq }

/-- `translate_trap`: an explicit `Term.Trap code` in a `trap`-capable model links to `Outcome.trap code`. -/
theorem translate_trap {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (code : TrapCode) (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .Trap code }
        atIdx np nr d env [] s)
      (fun _ => some (.trap code)) where
  mono := fuelMono_const _
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hRun :
          runCore p (n' + 1)
            (.insts f fd b { params := params, body := body, term := .Trap code }
              atIdx np nr d env [] s) = some (.Trapped code) := by
        change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_trap]
      refine ⟨by rw [hRun]; simp, by rw [hRun]; simp, ?_, ?_, ?_⟩
      · simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep]
      · intro _ _ hEq; rw [hRun] at hEq; nomatch hEq
      · intro c' hEq
        rw [hRun] at hEq; injection hEq with hEq'
        injection hEq' with hC; subst hC
        exact ⟨0, rfl⟩
  bwd := fun _ =>
    { bwd_ret := fun _ _ hEq => nomatch hEq
      bwd_trap := fun c' hEq => by
        injection hEq with hT
        injection hT with hC; subst hC
        refine ⟨1, ?_⟩
        change run_insts p 1 f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_trap] }

/-- `translate_unreachable`: in a non-`trap` function, a `Trap` / `unreachable()` site carries
    obligation `False` in `obs.safe`, linking vacuously to any model computation `m`. -/
theorem translate_unreachable {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (tag : RunTag (CoreD Wo X)) (m : CoreModelComp)
    (hUnreach : False) :
    TagLinks p tag m :=
  False.elim hUnreach

/-- `translate_jump`: an unconditional `Term.Jump edge` links to its target block's model `m`
    (`let`-bound join points and single-predecessor inlined blocks). -/
theorem translate_jump {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (edge : Edge (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {edgeVals : List Val} {m : CoreModelComp}
    (hEv : evalOpnds np nr env edge.args = some edgeVals)
    (hTarget : TagLinks p (.block f edge.to edgeVals s) m) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .Jump edge }
        atIdx np nr d env [] s)
      m where
  mono := hTarget.mono
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hStep :
          runCore p (n' + 1)
            (.insts f fd b { params := params, body := body, term := .Jump edge }
              atIdx np nr d env [] s) =
          runCore p n' (.block f edge.to edgeVals s) := by
        change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_jump, hEv]; rfl
      have hSub :
          subcallsReqCore p (progReq p) (n' + 1)
            (.insts f fd b { params := params, body := body, term := .Jump edge }
              atIdx np nr d env [] s) =
          subcallsReqCore p (progReq p) n' (.block f edge.to edgeVals s) := by
        simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hEv]
      have hF := hTarget.fwd n'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hStep]; exact hF.not_stuck
      · rw [hStep]; exact hF.not_exhausted
      · rw [hSub]; exact hF.subcalls_safe
      · intro res tr' hEq; rw [hStep] at hEq; exact hF.fwd_ret res tr' hEq
      · intro code hEq; rw [hStep] at hEq; exact hF.fwd_trap code hEq
  bwd := fun k =>
    { bwd_ret := fun res tr' hM => by
        rcases (hTarget.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
        refine ⟨n + 1, ?_⟩
        change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_jump, hEv]; exact hRun
      bwd_trap := fun code hM => by
        rcases (hTarget.bwd k).bwd_trap code hM with ⟨n, hRun⟩
        refine ⟨n + 1, ?_⟩
        change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_jump, hEv]; exact hRun }

/-- `translate_jump_delay`: `Term.Jump` charging one model fuel tick (`modelDelay m`), used on
    fuel-indexed (`div`) loop back-edges. -/
theorem translate_jump_delay {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (edge : Edge (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {edgeVals : List Val} {m : CoreModelComp}
    (hEv : evalOpnds np nr env edge.args = some edgeVals)
    (hTarget : TagLinks p (.block f edge.to edgeVals s) m) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .Jump edge }
        atIdx np nr d env [] s)
      (modelDelay m) where
  mono := fuelMono_modelDelay hTarget.mono
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hStep :
          runCore p (n' + 1)
            (.insts f fd b { params := params, body := body, term := .Jump edge }
              atIdx np nr d env [] s) =
          runCore p n' (.block f edge.to edgeVals s) := by
        change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_jump, hEv]; rfl
      have hSub :
          subcallsReqCore p (progReq p) (n' + 1)
            (.insts f fd b { params := params, body := body, term := .Jump edge }
              atIdx np nr d env [] s) =
          subcallsReqCore p (progReq p) n' (.block f edge.to edgeVals s) := by
        simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hEv]
      have hF := hTarget.fwd n'
      refine ⟨by rw [hStep]; exact hF.not_stuck,
              by rw [hStep]; exact hF.not_exhausted,
              by rw [hSub]; exact hF.subcalls_safe, ?_, ?_⟩
      · intro res tr' hEq; rw [hStep] at hEq
        rcases hF.fwd_ret res tr' hEq with ⟨k, hk⟩
        exact ⟨k + 1, hk⟩
      · intro code hEq; rw [hStep] at hEq
        rcases hF.fwd_trap code hEq with ⟨k, hk⟩
        exact ⟨k + 1, hk⟩
  bwd := fun k => by
    cases k with
    | zero =>
      exact { bwd_ret := (fun _ _ h => nomatch h), bwd_trap := (fun _ h => nomatch h) }
    | succ k' =>
      exact
        { bwd_ret := fun res tr' hM => by
            rcases (hTarget.bwd k').bwd_ret res tr' hM with ⟨n, hRun⟩
            refine ⟨n + 1, ?_⟩
            change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_jump, hEv]; exact hRun
          bwd_trap := fun code hM => by
            rcases (hTarget.bwd k').bwd_trap code hM with ⟨n, hRun⟩
            refine ⟨n + 1, ?_⟩
            change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_jump, hEv]; exact hRun }

/-- `translate_branch`: path-sensitive `Term.Branch`, supplying `c = true` to the `then`-edge
    and the negated condition `c = false` to the `else`-edge. -/
theorem translate_branch {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (cond : Opnd (CoreD Wo X)) (tEdge fEdge : Edge (CoreD Wo X))
    (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {c : Bool} {mT mF : CoreModelComp}
    (hCond : evalOpnd np nr env cond = some (.Bool c))
    (hTrue : c = true → ∃ tVals, evalOpnds np nr env tEdge.args = some tVals ∧
      TagLinks p (.block f tEdge.to tVals s) mT)
    (hFalse : c = false → ∃ fVals, evalOpnds np nr env fEdge.args = some fVals ∧
      TagLinks p (.block f fEdge.to fVals s) mF) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
        atIdx np nr d env [] s)
      (fun k => if c then mT k else mF k) := by
  cases c with
  | true =>
    rcases hTrue rfl with ⟨tVals, hEvT, hLinkT⟩
    simp only [↓reduceIte]
    refine
      { mono := hLinkT.mono
        fwd := fun n => by
          cases n with
          | zero => exact TagLinksFwdAt.zero p _ _
          | succ n' =>
            have hStep :
                runCore p (n' + 1)
                  (.insts f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
                    atIdx np nr d env [] s) =
                runCore p n' (.block f tEdge.to tVals s) := by
              change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
              rw [run_insts_nil_branch, hCond]; dsimp [CoreD]; rw [hEvT]; rfl
            have hSub :
                subcallsReqCore p (progReq p) (n' + 1)
                  (.insts f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
                    atIdx np nr d env [] s) =
                subcallsReqCore p (progReq p) n' (.block f tEdge.to tVals s) := by
              simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hCond, CoreD, hEvT]
            have hF := hLinkT.fwd n'
            refine ⟨by rw [hStep]; exact hF.not_stuck,
                    by rw [hStep]; exact hF.not_exhausted,
                    by rw [hSub]; exact hF.subcalls_safe,
                    fun res tr' hEq => by rw [hStep] at hEq; exact hF.fwd_ret res tr' hEq,
                    fun code hEq => by rw [hStep] at hEq; exact hF.fwd_trap code hEq⟩
        bwd := fun k =>
          { bwd_ret := fun res tr' hM => by
              rcases (hLinkT.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
              refine ⟨n + 1, ?_⟩
              change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
              rw [run_insts_nil_branch, hCond]; dsimp [CoreD]; rw [hEvT]; exact hRun
            bwd_trap := fun code hM => by
              rcases (hLinkT.bwd k).bwd_trap code hM with ⟨n, hRun⟩
              refine ⟨n + 1, ?_⟩
              change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
              rw [run_insts_nil_branch, hCond]; dsimp [CoreD]; rw [hEvT]; exact hRun } }
  | false =>
    rcases hFalse rfl with ⟨fVals, hEvF, hLinkF⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine
      { mono := hLinkF.mono
        fwd := fun n => by
          cases n with
          | zero => exact TagLinksFwdAt.zero p _ _
          | succ n' =>
            have hStep :
                runCore p (n' + 1)
                  (.insts f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
                    atIdx np nr d env [] s) =
                runCore p n' (.block f fEdge.to fVals s) := by
              change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
              rw [run_insts_nil_branch, hCond]; dsimp [CoreD]; rw [hEvF]; rfl
            have hSub :
                subcallsReqCore p (progReq p) (n' + 1)
                  (.insts f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
                    atIdx np nr d env [] s) =
                subcallsReqCore p (progReq p) n' (.block f fEdge.to fVals s) := by
              simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hCond, CoreD, hEvF]
            have hF := hLinkF.fwd n'
            refine ⟨by rw [hStep]; exact hF.not_stuck,
                    by rw [hStep]; exact hF.not_exhausted,
                    by rw [hSub]; exact hF.subcalls_safe,
                    fun res tr' hEq => by rw [hStep] at hEq; exact hF.fwd_ret res tr' hEq,
                    fun code hEq => by rw [hStep] at hEq; exact hF.fwd_trap code hEq⟩
        bwd := fun k =>
          { bwd_ret := fun res tr' hM => by
              rcases (hLinkF.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
              refine ⟨n + 1, ?_⟩
              change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
              rw [run_insts_nil_branch, hCond]; dsimp [CoreD]; rw [hEvF]; exact hRun
            bwd_trap := fun code hM => by
              rcases (hLinkF.bwd k).bwd_trap code hM with ⟨n, hRun⟩
              refine ⟨n + 1, ?_⟩
              change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
              rw [run_insts_nil_branch, hCond]; dsimp [CoreD]; rw [hEvF]; exact hRun } }

/-- `translate_switch`: `Term.Switch` multi-way dispatch over `Tree.getNat` with default fallback. -/
theorem translate_switch {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (scrut : Opnd (CoreD Wo X)) (casesTree : Tree Nat (Edge (CoreD Wo X)))
    (dflt : Edge (CoreD Wo X))
    (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {sv : Val} {key : Nat} {edgeVals : List Val} {mArm : Nat → CoreModelComp}
    (hScrut : evalOpnd np nr env scrut = some sv)
    (hKey : (CoreD Wo X).key sv = some key)
    (hEv : evalOpnds np nr env (match casesTree.getNat key with | some e => e | none => dflt).args = some edgeVals)
    (hArm : TagLinks p
      (.block f (match casesTree.getNat key with | some e => e | none => dflt).to edgeVals s)
      (mArm key)) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .Switch scrut casesTree dflt }
        atIdx np nr d env [] s)
      (mArm key) := by
  refine
    { mono := hArm.mono
      fwd := fun n => by
        cases n with
        | zero => exact TagLinksFwdAt.zero p _ _
        | succ n' =>
          have hStep :
              runCore p (n' + 1)
                (.insts f fd b { params := params, body := body, term := .Switch scrut casesTree dflt }
                  atIdx np nr d env [] s) =
              runCore p n'
                (.block f (match casesTree.getNat key with | some e => e | none => dflt).to edgeVals s) := by
            change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_switch, hScrut]
            cases sv with
            | Word _ _ | Agg _ _ =>
              dsimp [CoreD] at hKey ⊢; injection hKey with hk; subst hk
              cases hC : casesTree.getNat _ <;> simp only [hC] at hEv ⊢ <;> rw [hEv] <;> rfl
            | _ => nomatch hKey
          have hSub :
              subcallsReqCore p (progReq p) (n' + 1)
                (.insts f fd b { params := params, body := body, term := .Switch scrut casesTree dflt }
                  atIdx np nr d env [] s) =
              subcallsReqCore p (progReq p) n'
                (.block f (match casesTree.getNat key with | some e => e | none => dflt).to edgeVals s) := by
            simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep]
            rw [hScrut]
            cases sv with
            | Word _ _ | Agg _ _ =>
              dsimp [CoreD] at hKey ⊢; injection hKey with hk; subst hk
              cases hC : casesTree.getNat _ <;> simp only [hC] at hEv ⊢ <;> rw [hEv]
            | _ => nomatch hKey
          have hF := hArm.fwd n'
          refine ⟨by rw [hStep]; exact hF.not_stuck,
                  by rw [hStep]; exact hF.not_exhausted,
                  by rw [hSub]; exact hF.subcalls_safe,
                  fun res tr' hEq => by rw [hStep] at hEq; exact hF.fwd_ret res tr' hEq,
                  fun code hEq => by rw [hStep] at hEq; exact hF.fwd_trap code hEq⟩
      bwd := fun k =>
        { bwd_ret := fun res tr' hM => by
            rcases (hArm.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
            refine ⟨n + 1, ?_⟩
            change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_switch, hScrut]
            cases sv with
            | Word _ _ | Agg _ _ =>
              dsimp [CoreD] at hKey ⊢; injection hKey with hk; subst hk
              cases hC : casesTree.getNat _ <;> simp only [hC] at hEv hRun ⊢ <;> rw [hEv] <;> exact hRun
            | _ => nomatch hKey
          bwd_trap := fun code hM => by
            rcases (hArm.bwd k).bwd_trap code hM with ⟨n, hRun⟩
            refine ⟨n + 1, ?_⟩
            change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_switch, hScrut]
            cases sv with
            | Word _ _ | Agg _ _ =>
              dsimp [CoreD] at hKey ⊢; injection hKey with hk; subst hk
              cases hC : casesTree.getNat _ <;> simp only [hC] at hEv hRun ⊢ <;> rw [hEv] <;> exact hRun
            | _ => nomatch hKey } }

/-- `translate_tailcall`: direct `Term.TailCall (.Direct fid)` passing callee's `requires` proof. -/
theorem translate_tailcall {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (fid : FunId) (argOpnds : List (Opnd (CoreD Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {callArgs : List Val} {mCallee : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some callArgs)
    (hPre : progReq p fid callArgs s)
    (hCallee : TagLinks p (.fun_ fid callArgs s) mCallee) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .TailCall (.Direct fid) argOpnds }
        atIdx np nr d env [] s)
      mCallee where
  mono := hCallee.mono
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hStep :
          runCore p (n' + 1)
            (.insts f fd b { params := params, body := body, term := .TailCall (.Direct fid) argOpnds }
              atIdx np nr d env [] s) =
          runCore p n' (.fun_ fid callArgs s) := by
        change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_tailcall_direct, hEv]; rfl
      have hF := hCallee.fwd n'
      refine ⟨by rw [hStep]; exact hF.not_stuck,
              by rw [hStep]; exact hF.not_exhausted, ?_, ?_, ?_⟩
      · simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hEv]
        exact ⟨hPre, hF.subcalls_safe⟩
      · intro res tr' hEq; rw [hStep] at hEq; exact hF.fwd_ret res tr' hEq
      · intro code hEq; rw [hStep] at hEq; exact hF.fwd_trap code hEq
  bwd := fun k =>
    { bwd_ret := fun res tr' hM => by
        rcases (hCallee.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
        refine ⟨n + 1, ?_⟩
        change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_tailcall_direct, hEv]; exact hRun
      bwd_trap := fun code hM => by
        rcases (hCallee.bwd k).bwd_trap code hM with ⟨n, hRun⟩
        refine ⟨n + 1, ?_⟩
        change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_tailcall_direct, hEv]; exact hRun }

/-- `translate_tailcall_delay`: direct `Term.TailCall` charging one model fuel tick (`div` SCCs). -/
theorem translate_tailcall_delay {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (fid : FunId) (argOpnds : List (Opnd (CoreD Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {callArgs : List Val} {mCallee : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some callArgs)
    (hPre : progReq p fid callArgs s)
    (hCallee : TagLinks p (.fun_ fid callArgs s) mCallee) :
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .TailCall (.Direct fid) argOpnds }
        atIdx np nr d env [] s)
      (modelDelay mCallee) where
  mono := fuelMono_modelDelay hCallee.mono
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hStep :
          runCore p (n' + 1)
            (.insts f fd b { params := params, body := body, term := .TailCall (.Direct fid) argOpnds }
              atIdx np nr d env [] s) =
          runCore p n' (.fun_ fid callArgs s) := by
        change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
        rw [run_insts_nil_tailcall_direct, hEv]; rfl
      have hF := hCallee.fwd n'
      refine ⟨by rw [hStep]; exact hF.not_stuck,
              by rw [hStep]; exact hF.not_exhausted, ?_, ?_, ?_⟩
      · simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hEv]
        exact ⟨hPre, hF.subcalls_safe⟩
      · intro res tr' hEq; rw [hStep] at hEq
        rcases hF.fwd_ret res tr' hEq with ⟨k, hk⟩; exact ⟨k + 1, hk⟩
      · intro code hEq; rw [hStep] at hEq
        rcases hF.fwd_trap code hEq with ⟨k, hk⟩; exact ⟨k + 1, hk⟩
  bwd := fun k => by
    cases k with
    | zero => exact { bwd_ret := (fun _ _ h => nomatch h), bwd_trap := (fun _ h => nomatch h) }
    | succ k' =>
      exact
        { bwd_ret := fun res tr' hM => by
            rcases (hCallee.bwd k').bwd_ret res tr' hM with ⟨n, hRun⟩
            refine ⟨n + 1, ?_⟩
            change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_tailcall_direct, hEv]; exact hRun
          bwd_trap := fun code hM => by
            rcases (hCallee.bwd k').bwd_trap code hM with ⟨n, hRun⟩
            refine ⟨n + 1, ?_⟩
            change run_insts p (n + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_tailcall_direct, hEv]; exact hRun }

/-- `translate_tailcall_extern`: `Term.TailCall (.Extern eid)` appending one oracle interaction to `CoreTrace`. -/
theorem translate_tailcall_extern {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (params : List TyIx) (body : List (Inst (CoreD Wo X) × List TyIx))
    (eid : ExternId) (sig : ExternSig) (argOpnds : List (Opnd (CoreD Wo X)))
    (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace)
    {callArgs : List Val}
    (hEv : evalOpnds np nr env argOpnds = some callArgs)
    (hExt : p.externs.get eid = some sig)
    (hAr : Nat.beq callArgs.length sig.arity = true) :
    let ans := Wo.answer s eid callArgs
    let ev : TraceEvent := { ext := eid, args := Vals.ofList callArgs, answer := Vals.ofList ans }
    TagLinks p
      (.insts f fd b { params := params, body := body, term := .TailCall (.Extern eid) argOpnds }
        atIdx np nr d env [] s)
      (fun _ => some (.ok (ans, s ++ [ev]))) := by
  dsimp only
  let ans := Wo.answer s eid callArgs
  let ev : TraceEvent := { ext := eid, args := Vals.ofList callArgs, answer := Vals.ofList ans }
  refine
    { mono := fuelMono_const _
      fwd := fun n => by
        cases n with
        | zero => exact TagLinksFwdAt.zero p _ _
        | succ n' =>
          have hRun :
              runCore p (n' + 1)
                (.insts f fd b { params := params, body := body, term := .TailCall (.Extern eid) argOpnds }
                  atIdx np nr d env [] s) = some (.Ret ans (s ++ [ev])) := by
            change run_insts p (n' + 1) f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_tailcall_extern, hEv]; dsimp only; rw [hExt]; dsimp only; rw [hAr]
          refine ⟨by rw [hRun]; simp, by rw [hRun]; simp, ?_, ?_, ?_⟩
          · simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, subcallsTermStep, hEv]
          · intro res tr' hEq
            rw [hRun] at hEq; injection hEq with hEq'
            injection hEq' with h1 h2; subst h1; subst h2
            exact ⟨0, rfl⟩
          · intro _ hEq; rw [hRun] at hEq; nomatch hEq
      bwd := fun _ =>
        { bwd_ret := fun res tr' hEq => by
            injection hEq with hOk; injection hOk with hP
            injection hP with h1 h2; subst h1; subst h2
            refine ⟨1, ?_⟩
            change run_insts p 1 f fd b _ atIdx np nr d env [] s = _
            rw [run_insts_nil_tailcall_extern, hEv]; dsimp only; rw [hExt]; dsimp only; rw [hAr]
          bwd_trap := fun _ hEq => nomatch hEq } }

/-! ### 6.2 Core Operations (`translate_op`, `translate_chk_safe`, `translate_chk_trap`, `translate_ext`) -/

/-- `translate_op_next`: any Core operation stepping `.Next resVals s'` binds `resVals` and
    continues with `mCont`. -/
theorem translate_op_next {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (tagged : Tagged) (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {argVals resVals : List Val} {s' : CoreTrace} {mCont : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hStep : coreStepOp X tagged argVals s = .Next resVals s')
    (hLen : Nat.beq resVals.length resTys.length = true)
    (hCont : TagLinks p
      (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
        (bindResults d (np + nr) resVals env) rest s')
      mCont) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env ((.Op tagged argOpnds, resTys) :: rest) s)
      mCont where
  mono := hCont.mono
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hRunEq :
          runCore p (n' + 1)
            (.insts f fd b blk atIdx np nr d env ((.Op tagged argOpnds, resTys) :: rest) s) =
          runCore p (n' + 1)
            (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
              (bindResults d (np + nr) resVals env) rest s') := by
        change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
        rw [run_insts_cons_op, hEv]; dsimp [CoreD]; rw [hStep]; dsimp only; rw [hLen]; rfl
      have hSubEq :
          subcallsReqCore p (progReq p) (n' + 1)
            (.insts f fd b blk atIdx np nr d env ((.Op tagged argOpnds, resTys) :: rest) s) =
          subcallsReqCore p (progReq p) (n' + 1)
            (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
              (bindResults d (np + nr) resVals env) rest s') := by
        simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, hEv, CoreD]
        rw [hStep]; dsimp only; rw [hLen]
      have hF := hCont.fwd (n' + 1)
      refine ⟨by rw [hRunEq]; exact hF.not_stuck,
              by rw [hRunEq]; exact hF.not_exhausted,
              by rw [hSubEq]; exact hF.subcalls_safe,
              fun res tr' hEq => by rw [hRunEq] at hEq; exact hF.fwd_ret res tr' hEq,
              fun code hEq => by rw [hRunEq] at hEq; exact hF.fwd_trap code hEq⟩
  bwd := fun k =>
    { bwd_ret := fun res tr' hM => by
        rcases (hCont.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
        cases n with
        | zero => nomatch hRun
        | succ n' =>
          refine ⟨n' + 1, ?_⟩
          change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
          rw [run_insts_cons_op, hEv]; dsimp [CoreD]; rw [hStep]; dsimp only; rw [hLen]
          exact hRun
      bwd_trap := fun code hM => by
        rcases (hCont.bwd k).bwd_trap code hM with ⟨n, hRun⟩
        cases n with
        | zero => nomatch hRun
        | succ n' =>
          refine ⟨n' + 1, ?_⟩
          change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
          rw [run_insts_cons_op, hEv]; dsimp [CoreD]; rw [hStep]; dsimp only; rw [hLen]
          exact hRun }

/-- `translate_chk_safe`: in a non-`trap` function, a checked operation (`Chk`, `Narrow`, `Index`,
    `Update`, `SubSlice`) whose safety obligation (`∀ k, coreStepOp ... ≠ .Trap k`) is discharged
    from `obs.safe` never traps and steps deterministically to `mCont`. -/
theorem translate_chk_safe {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (tagged : Tagged) (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {argVals : List Val} {mCont : List Val → CoreTrace → CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hNotStuck : coreStepOp X tagged argVals s ≠ .Stuck)
    (hNoTrapOb : ∀ kind : TrapKind, coreStepOp X tagged argVals s ≠ .Trap kind)
    (hLen : ∀ resVals s', coreStepOp X tagged argVals s = .Next resVals s' →
      Nat.beq resVals.length resTys.length = true)
    (hCont : ∀ resVals s', coreStepOp X tagged argVals s = .Next resVals s' →
      TagLinks p
        (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')
        (mCont resVals s')) :
    ∃ resVals s',
      coreStepOp X tagged argVals s = .Next resVals s' ∧
      TagLinks p
        (.insts f fd b blk atIdx np nr d env ((.Op tagged argOpnds, resTys) :: rest) s)
        (mCont resVals s') := by
  cases hOp : coreStepOp X tagged argVals s with
  | Next resVals s' =>
    exact ⟨resVals, s', rfl,
      translate_op_next p f fd b blk atIdx np nr d env tagged argOpnds resTys rest s
        hEv hOp (hLen resVals s' hOp) (hCont resVals s' hOp)⟩
  | Trap kind => exact False.elim (hNoTrapOb kind hOp)
  | Exhausted => exact False.elim (coreStepOp_ne_exhausted X tagged argVals s hOp)
  | Stuck => exact False.elim (hNotStuck hOp)

/-- `translate_chk_trap`: in a `trap`-capable function, a checked operation keeps its trap branch
    in the `Outcome` model at site `siteId`. -/
theorem translate_chk_trap {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (tagged : Tagged) (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {argVals : List Val} {siteId : Nat}
    {mCont : List Val → CoreTrace → CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hSite : findSite fd.sites { blk := b, «at» := atIdx } = some siteId)
    (hNotStuck : coreStepOp X tagged argVals s ≠ .Stuck)
    (hLen : ∀ resVals s', coreStepOp X tagged argVals s = .Next resVals s' →
      Nat.beq resVals.length resTys.length = true)
    (hCont : ∀ resVals s', coreStepOp X tagged argVals s = .Next resVals s' →
      TagLinks p
        (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')
        (mCont resVals s')) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env ((.Op tagged argOpnds, resTys) :: rest) s)
      (match coreStepOp X tagged argVals s with
       | .Next resVals s' => mCont resVals s'
       | .Trap kind => fun _ => some (.trap { kind := kind, «fun» := f, site := siteId })
       | _ => fun _ => none) := by
  cases hOp : coreStepOp X tagged argVals s with
  | Next resVals s' =>
    dsimp only
    exact translate_op_next p f fd b blk atIdx np nr d env tagged argOpnds resTys rest s
      hEv hOp (hLen resVals s' hOp) (hCont resVals s' hOp)
  | Trap kind =>
    dsimp only
    refine
      { mono := fuelMono_const _
        fwd := fun n => by
          cases n with
          | zero => exact TagLinksFwdAt.zero p _ _
          | succ n' =>
            have hRun :
                runCore p (n' + 1)
                  (.insts f fd b blk atIdx np nr d env ((.Op tagged argOpnds, resTys) :: rest) s) =
                some (.Trapped { kind := kind, «fun» := f, site := siteId }) := by
              change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
              rw [run_insts_cons_op, hEv]; dsimp [CoreD]; rw [hOp]; dsimp only; rw [hSite]
            refine ⟨by rw [hRun]; simp, by rw [hRun]; simp, ?_, ?_, ?_⟩
            · simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, hEv, CoreD]
              rw [hOp]; trivial
            · intro _ _ hEq; rw [hRun] at hEq; nomatch hEq
            · intro c' hEq
              rw [hRun] at hEq; injection hEq with hEq'
              injection hEq' with hC; subst hC
              exact ⟨0, rfl⟩
        bwd := fun _ =>
          { bwd_ret := fun _ _ hEq => nomatch hEq
            bwd_trap := fun c' hEq => by
              injection hEq with hT; injection hT with hC; subst hC
              refine ⟨1, ?_⟩
              change run_insts p 1 f fd b blk atIdx np nr d env _ s = _
              rw [run_insts_cons_op, hEv]; dsimp [CoreD]; rw [hOp]; dsimp only; rw [hSite] } }
  | Exhausted => exact False.elim (coreStepOp_ne_exhausted X tagged argVals s hOp)
  | Stuck => exact False.elim (hNotStuck hOp)

/-- `translate_wrap`: total wrapping binary arithmetic / bitwise operation (`CoreOp.Wrap`). -/
theorem translate_wrap {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (bin : Bin) (w : W) (pk : PrimKey) (tag : SurfTag)
    (argOpnds : List (Opnd (CoreD Wo X))) (ty : TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {x y res : Nat} {w2 : W} {mCont : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some [.Word w x, .Word w2 y])
    (hWidth : (match bin with | .Shl | .Shr => W.beq w w | _ => W.beq w w && W.beq w2 w) = true)
    (hWrap : evalWrapBin bin w pk x y = some res)
    (hCont : TagLinks p
      (.insts f fd b blk (atIdx + 1) np (nr + 1) d
        (bindResults d (np + nr) [.Word w res] env) rest s)
      mCont) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env
        ((.Op { op := .Wrap bin w pk, tag := tag } argOpnds, [ty]) :: rest) s)
      mCont := by
  have hStep : coreStepOp X { op := .Wrap bin w pk, tag := tag } [.Word w x, .Word w2 y] s =
      .Next [.Word w res] s := by
    cases bin <;> simp_all [coreStepOp]
  exact translate_op_next p f fd b blk atIdx np nr d env _ argOpnds [ty] rest s hEv hStep rfl hCont

/-- `translate_cmp`: word comparison operation (`CoreOp.Cmp`). -/
theorem translate_cmp {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (rel : CmpRel) (sg : Sg) (w : W) (tag : SurfTag)
    (argOpnds : List (Opnd (CoreD Wo X))) (ty : TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {x y : Nat} {mCont : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some [.Word w x, .Word w y])
    (hCont : TagLinks p
      (.insts f fd b blk (atIdx + 1) np (nr + 1) d
        (bindResults d (np + nr) [.Bool (evalCmp rel sg w x y)] env) rest s)
      mCont) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env
        ((.Op { op := .Cmp rel sg w, tag := tag } argOpnds, [ty]) :: rest) s)
      mCont := by
  have hW : W.beq w w = true := by cases w <;> rfl
  have hStep : coreStepOp X { op := .Cmp rel sg w, tag := tag } [.Word w x, .Word w y] s =
      .Next [.Bool (evalCmp rel sg w x y)] s := by
    simp [coreStepOp, hW]
  exact translate_op_next p f fd b blk atIdx np nr d env _ argOpnds [ty] rest s hEv hStep rfl hCont

/-- `translate_ext`: generic per-construct lemma for userland `#[ext_op(def)]` operations
    (`CoreOp.Ext opKey`): generic over the userland definition
    `X.eval opKey`, so adding a new extension operation changes no existing proof or hash. -/
theorem translate_ext {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (opKey : OpKey) (tag : SurfTag)
    (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {argVals outs : List Val} {mCont : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hArgsNoTok : argVals.any valHasTokBool = false)
    (hEvalExt : X.eval opKey argVals = some outs)
    (hOutsNoTok : outs.any valHasTokBool = false)
    (hLen : Nat.beq outs.length resTys.length = true)
    (hCont : TagLinks p
      (.insts f fd b blk (atIdx + 1) np (nr + outs.length) d
        (bindResults d (np + nr) outs env) rest s)
      mCont) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env
        ((.Op { op := .Ext opKey, tag := tag } argOpnds, resTys) :: rest) s)
      mCont := by
  have hStep : coreStepOp X { op := .Ext opKey, tag := tag } argVals s = .Next outs s := by
    simp [coreStepOp, hArgsNoTok, hEvalExt, hOutsNoTok]
  exact translate_op_next p f fd b blk atIdx np nr d env _ argOpnds resTys rest s hEv hStep hLen hCont

/-! ### 6.3 Function & Extern Calls (`translate_call`, `translate_call_safe`, `translate_call_ind`, `translate_call_extern`) -/

/-- `translate_call`: direct call `Inst.Call (.Direct fid) argOpnds`, passing `progReq p fid argVals s`
    as a proof obligation and sequencing `mCallee` into `mCont`. -/
theorem translate_call {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (fid : FunId) (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {argVals : List Val} {mCallee : CoreModelComp}
    {mCont : List Val → CoreTrace → CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hPreCallee : progReq p fid argVals s)
    (hCallee : TagLinks p (.fun_ fid argVals s) mCallee)
    (hArityOk : ∀ k resVals s', mCallee k = some (.ok (resVals, s')) →
      Nat.beq resVals.length resTys.length = true)
    (hCont : ∀ resVals s',
      (∃ k, mCallee k = some (.ok (resVals, s'))) →
      Nat.beq resVals.length resTys.length = true →
      TagLinks p
        (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')
        (mCont resVals s')) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env ((.Call (.Direct fid) argOpnds, resTys) :: rest) s)
      (modelSeq mCallee mCont) where
  mono := by
    intro k1 k2 hle out h1
    unfold modelSeq at h1 ⊢
    cases hm1 : mCallee k1 with
    | none => rw [hm1] at h1; nomatch h1
    | some cRes =>
      rw [hm1] at h1
      rw [hCallee.mono hle hm1]
      cases cRes with
      | trap _ => exact h1
      | ok pair =>
        rcases pair with ⟨resVals, s'⟩
        have hAr := hArityOk k1 resVals s' hm1
        exact (hCont resVals s' ⟨k1, hm1⟩ hAr).mono hle h1
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hFC := hCallee.fwd n'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s ≠ some .Stuck
        rw [run_insts_cons_call_direct, hEv]; dsimp only
        cases hRunC : run_fun p n' fid argVals s with
        | none => simp
        | some cOut =>
          cases cOut with
          | Ret resVals s' =>
            rcases hFC.fwd_ret resVals s' hRunC with ⟨k1, hk1⟩
            have hAr := hArityOk k1 resVals s' hk1
            dsimp only; rw [hAr]; dsimp only
            exact ((hCont resVals s' ⟨k1, hk1⟩ hAr).fwd (n' + 1)).not_stuck
          | Trapped _ => simp
          | Exhausted => exact False.elim (hFC.not_exhausted hRunC)
          | Stuck => exact False.elim (hFC.not_stuck hRunC)
      · change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s ≠ some .Exhausted
        rw [run_insts_cons_call_direct, hEv]; dsimp only
        cases hRunC : run_fun p n' fid argVals s with
        | none => simp
        | some cOut =>
          cases cOut with
          | Ret resVals s' =>
            rcases hFC.fwd_ret resVals s' hRunC with ⟨k1, hk1⟩
            have hAr := hArityOk k1 resVals s' hk1
            dsimp only; rw [hAr]; dsimp only
            exact ((hCont resVals s' ⟨k1, hk1⟩ hAr).fwd (n' + 1)).not_exhausted
          | Trapped _ => simp
          | Exhausted => exact False.elim (hFC.not_exhausted hRunC)
          | Stuck => exact False.elim (hFC.not_stuck hRunC)
      · simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, hEv]
        refine ⟨hPreCallee, hFC.subcalls_safe, ?_⟩
        cases hRunC : runCore p n' (.fun_ fid argVals s) with
        | none => trivial
        | some cOut =>
          cases cOut with
          | Ret resVals s' =>
            rcases hFC.fwd_ret resVals s' hRunC with ⟨k1, hk1⟩
            have hAr := hArityOk k1 resVals s' hk1
            dsimp only; rw [hAr]
            exact ((hCont resVals s' ⟨k1, hk1⟩ hAr).fwd (n' + 1)).subcalls_safe
          | _ => trivial
      · intro res tr' hRun
        change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _ at hRun
        rw [run_insts_cons_call_direct, hEv] at hRun; dsimp only at hRun
        cases hRunC : run_fun p n' fid argVals s with
        | none => rw [hRunC] at hRun; nomatch hRun
        | some cOut =>
          rw [hRunC] at hRun
          cases cOut with
          | Ret resVals s' =>
            rcases hFC.fwd_ret resVals s' hRunC with ⟨k1, hk1⟩
            have hAr := hArityOk k1 resVals s' hk1
            dsimp only at hRun; rw [hAr] at hRun; dsimp only at hRun
            rcases ((hCont resVals s' ⟨k1, hk1⟩ hAr).fwd (n' + 1)).fwd_ret res tr' hRun with ⟨k2, hk2⟩
            refine ⟨k1 + k2, ?_⟩
            unfold modelSeq
            rw [hCallee.mono (Nat.le_add_right k1 k2) hk1]
            exact (hCont resVals s' ⟨k1, hk1⟩ hAr).mono (Nat.le_add_left k2 k1) hk2
          | Trapped _ => nomatch hRun
          | Exhausted => exact False.elim (hFC.not_exhausted hRunC)
          | Stuck => exact False.elim (hFC.not_stuck hRunC)
      · intro code hRun
        change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _ at hRun
        rw [run_insts_cons_call_direct, hEv] at hRun; dsimp only at hRun
        cases hRunC : run_fun p n' fid argVals s with
        | none => rw [hRunC] at hRun; nomatch hRun
        | some cOut =>
          rw [hRunC] at hRun
          cases cOut with
          | Ret resVals s' =>
            rcases hFC.fwd_ret resVals s' hRunC with ⟨k1, hk1⟩
            have hAr := hArityOk k1 resVals s' hk1
            dsimp only at hRun; rw [hAr] at hRun; dsimp only at hRun
            rcases ((hCont resVals s' ⟨k1, hk1⟩ hAr).fwd (n' + 1)).fwd_trap code hRun with ⟨k2, hk2⟩
            refine ⟨k1 + k2, ?_⟩
            unfold modelSeq
            rw [hCallee.mono (Nat.le_add_right k1 k2) hk1]
            exact (hCont resVals s' ⟨k1, hk1⟩ hAr).mono (Nat.le_add_left k2 k1) hk2
          | Trapped c0 =>
            injection hRun with hT; injection hT with hC; subst hC
            rcases hFC.fwd_trap c0 hRunC with ⟨k1, hk1⟩
            refine ⟨k1, ?_⟩
            unfold modelSeq; rw [hk1]
          | Exhausted => exact False.elim (hFC.not_exhausted hRunC)
          | Stuck => exact False.elim (hFC.not_stuck hRunC)
  bwd := fun k =>
    { bwd_ret := fun res tr' hM => by
        unfold modelSeq at hM
        cases hm1 : mCallee k with
        | none => rw [hm1] at hM; nomatch hM
        | some cRes =>
          rw [hm1] at hM
          cases cRes with
          | trap _ => nomatch hM
          | ok pair =>
            rcases pair with ⟨resVals, s'⟩
            have hAr := hArityOk k resVals s' hm1
            rcases (hCallee.bwd k).bwd_ret resVals s' hm1 with ⟨n1, hRun1⟩
            rcases ((hCont resVals s' ⟨k, hm1⟩ hAr).bwd k).bwd_ret res tr' hM with ⟨n2, hRun2⟩
            refine ⟨n1 + n2 + 1, ?_⟩
            have hRun1Big : run_fun p (n1 + n2) fid argVals s = some (.Ret resVals s') :=
              run_mono p (Nat.le_add_right n1 n2) fid argVals s hRun1
            have hRun2Big :
                run_insts p (n1 + n2 + 1) f fd b blk (atIdx + 1) np (nr + resVals.length) d
                  (bindResults d (np + nr) resVals env) rest s' = some (.Ret res tr') :=
              run_insts_mono p (by omega) f fd b blk _ np _ d _ rest s' hRun2
            change run_insts p (n1 + n2 + 1) f fd b blk atIdx np nr d env _ s = _
            rw [run_insts_cons_call_direct, hEv]; dsimp only
            rw [hRun1Big]; dsimp only; rw [hAr]; exact hRun2Big
      bwd_trap := fun code hM => by
        unfold modelSeq at hM
        cases hm1 : mCallee k with
        | none => rw [hm1] at hM; nomatch hM
        | some cRes =>
          rw [hm1] at hM
          cases cRes with
          | trap c0 =>
            injection hM with hT; injection hT with hC; subst hC
            rcases (hCallee.bwd k).bwd_trap c0 hm1 with ⟨n1, hRun1⟩
            refine ⟨n1 + 1, ?_⟩
            change run_fun p n1 fid argVals s = _ at hRun1
            change run_insts p (n1 + 1) f fd b blk atIdx np nr d env _ s = _
            rw [run_insts_cons_call_direct, hEv]; dsimp only; rw [hRun1]
          | ok pair =>
            rcases pair with ⟨resVals, s'⟩
            have hAr := hArityOk k resVals s' hm1
            rcases (hCallee.bwd k).bwd_ret resVals s' hm1 with ⟨n1, hRun1⟩
            rcases ((hCont resVals s' ⟨k, hm1⟩ hAr).bwd k).bwd_trap code hM with ⟨n2, hRun2⟩
            refine ⟨n1 + n2 + 1, ?_⟩
            have hRun1Big : run_fun p (n1 + n2) fid argVals s = some (.Ret resVals s') :=
              run_mono p (Nat.le_add_right n1 n2) fid argVals s hRun1
            have hRun2Big :
                run_insts p (n1 + n2 + 1) f fd b blk (atIdx + 1) np (nr + resVals.length) d
                  (bindResults d (np + nr) resVals env) rest s' = some (.Trapped code) :=
              run_insts_mono p (by omega) f fd b blk _ np _ d _ rest s' hRun2
            change run_insts p (n1 + n2 + 1) f fd b blk atIdx np nr d env _ s = _
            rw [run_insts_cons_call_direct, hEv]; dsimp only
            rw [hRun1Big]; dsimp only; rw [hAr]; exact hRun2Big }

/-- `translate_call_safe`: calling a `trap` function inside a non-`trap` caller with the
    checked-site obligation `ModelTrapFree mCallee` (`!g(args).traps()`, discharged via `ok_if`
    or a law on `g`) guarantees `modelSeq mCallee mCont` is trap-free whenever `mCont` is. -/
theorem modelSeq_trapFree {mCallee : CoreModelComp}
    {mCont : List Val → CoreTrace → CoreModelComp}
    (hCalleeTF : ModelTrapFree mCallee)
    (hContTF : ∀ resVals s', (∃ k, mCallee k = some (.ok (resVals, s'))) →
      ModelTrapFree (mCont resVals s')) :
    ModelTrapFree (modelSeq mCallee mCont) := by
  intro k code hEq
  unfold modelSeq at hEq
  cases hm1 : mCallee k with
  | none => rw [hm1] at hEq; nomatch hEq
  | some cRes =>
    rw [hm1] at hEq
    cases cRes with
    | trap c0 => exact hCalleeTF k c0 hm1
    | ok pair =>
      rcases pair with ⟨resVals, s'⟩
      exact hContTF resVals s' ⟨k, hm1⟩ k code hEq

/-- `translate_call_ind`: indirect call `Inst.CallInd fnOpnd argOpnds` through `Val.Fn fid`
    (capabilities and `#[dict]` dictionaries). -/
theorem translate_call_ind {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (fnOpnd : Opnd (CoreD Wo X)) (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {fid : FunId} {argVals : List Val} {mCallee : CoreModelComp}
    {mCont : List Val → CoreTrace → CoreModelComp}
    (hEvFn : evalOpnd np nr env fnOpnd = some (.Fn fid))
    (hEvArgs : evalOpnds np nr env argOpnds = some argVals)
    (hPreCallee : progReq p fid argVals s)
    (hCallee : TagLinks p (.fun_ fid argVals s) mCallee)
    (hArityOk : ∀ k resVals s', mCallee k = some (.ok (resVals, s')) →
      Nat.beq resVals.length resTys.length = true)
    (hCont : ∀ resVals s',
      (∃ k, mCallee k = some (.ok (resVals, s'))) →
      Nat.beq resVals.length resTys.length = true →
      TagLinks p
        (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')
        (mCont resVals s')) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env ((.CallInd fnOpnd argOpnds, resTys) :: rest) s)
      (modelSeq mCallee mCont) := by
  have hDirect := translate_call p f fd b blk atIdx np nr d env fid argOpnds resTys rest s
    hEvArgs hPreCallee hCallee hArityOk hCont
  have hRunEq : ∀ n,
      runCore p n (.insts f fd b blk atIdx np nr d env ((.CallInd fnOpnd argOpnds, resTys) :: rest) s) =
      runCore p n (.insts f fd b blk atIdx np nr d env ((.Call (.Direct fid) argOpnds, resTys) :: rest) s) := by
    intro n
    cases n with
    | zero => rfl
    | succ n' =>
      change run_insts p (n' + 1) _ _ _ _ _ _ _ _ _ _ _ = run_insts p (n' + 1) _ _ _ _ _ _ _ _ _ _ _
      rw [run_insts_cons_call_ind, run_insts_cons_call_direct, hEvFn, hEvArgs]
  have hSubEq : ∀ n,
      subcallsReqCore p (progReq p) n
        (.insts f fd b blk atIdx np nr d env ((.CallInd fnOpnd argOpnds, resTys) :: rest) s) =
      subcallsReqCore p (progReq p) n
        (.insts f fd b blk atIdx np nr d env ((.Call (.Direct fid) argOpnds, resTys) :: rest) s) := by
    intro n
    cases n with
    | zero => rfl
    | succ n' =>
      simp [subcallsReqCore_succ, subcallsStep, subcallsInstsStep, hEvFn, hEvArgs, CoreD]
  exact
    { mono := hDirect.mono
      fwd := fun n =>
        { not_stuck     := by rw [hRunEq n]; exact (hDirect.fwd n).not_stuck
          not_exhausted := by rw [hRunEq n]; exact (hDirect.fwd n).not_exhausted
          subcalls_safe := by rw [hSubEq n]; exact (hDirect.fwd n).subcalls_safe
          fwd_ret       := fun r t h => by rw [hRunEq n] at h; exact (hDirect.fwd n).fwd_ret r t h
          fwd_trap      := fun c h => by rw [hRunEq n] at h; exact (hDirect.fwd n).fwd_trap c h }
      bwd := fun k =>
        { bwd_ret := fun r t hM => by
            rcases (hDirect.bwd k).bwd_ret r t hM with ⟨n, hn⟩
            exact ⟨n, by rw [hRunEq n]; exact hn⟩
          bwd_trap := fun c hM => by
            rcases (hDirect.bwd k).bwd_trap c hM with ⟨n, hn⟩
            exact ⟨n, by rw [hRunEq n]; exact hn⟩ } }

/-- `translate_call_extern`: `Inst.Call (.Extern eid) argOpnds` appending `(eid, argVals, ans)` to `CoreTrace`. -/
theorem translate_call_extern {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (atIdx np nr d : Nat) (env : Radix Val)
    (eid : ExternId) (sig : ExternSig) (argOpnds : List (Opnd (CoreD Wo X))) (resTys : List TyIx)
    (rest : List (Inst (CoreD Wo X) × List TyIx)) (s : CoreTrace)
    {argVals : List Val} {mCont : CoreModelComp}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hExt : p.externs.get eid = some sig)
    (hAr : Nat.beq argVals.length sig.arity = true)
    (hLen : Nat.beq (Wo.answer s eid argVals).length resTys.length = true)
    (hCont :
      let ans := Wo.answer s eid argVals
      let ev : TraceEvent := { ext := eid, args := Vals.ofList argVals, answer := Vals.ofList ans }
      TagLinks p
        (.insts f fd b blk (atIdx + 1) np (nr + ans.length) d
          (bindResults d (np + nr) ans env) rest (s ++ [ev]))
        mCont) :
    TagLinks p
      (.insts f fd b blk atIdx np nr d env ((.Call (.Extern eid) argOpnds, resTys) :: rest) s)
      mCont := by
  dsimp only at hCont
  let ans := Wo.answer s eid argVals
  let ev : TraceEvent := { ext := eid, args := Vals.ofList argVals, answer := Vals.ofList ans }
  refine
    { mono := hCont.mono
      fwd := fun n => by
        cases n with
        | zero => exact TagLinksFwdAt.zero p _ _
        | succ n' =>
          have hRunEq :
              runCore p (n' + 1)
                (.insts f fd b blk atIdx np nr d env ((.Call (.Extern eid) argOpnds, resTys) :: rest) s) =
              runCore p (n' + 1)
                (.insts f fd b blk (atIdx + 1) np (nr + ans.length) d
                  (bindResults d (np + nr) ans env) rest (s ++ [ev])) := by
            change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
            rw [run_insts_cons_call_extern, hEv]; dsimp only; rw [hExt]; dsimp only
            rw [hAr]; dsimp [CoreD]; rw [hLen]; rfl
          have hSubEq :
              subcallsReqCore p (progReq p) (n' + 1)
                (.insts f fd b blk atIdx np nr d env ((.Call (.Extern eid) argOpnds, resTys) :: rest) s) =
              subcallsReqCore p (progReq p) (n' + 1)
                (.insts f fd b blk (atIdx + 1) np (nr + ans.length) d
                  (bindResults d (np + nr) ans env) rest (s ++ [ev])) := by
            simp only [subcallsReqCore_succ, subcallsStep, subcallsInstsStep]
            rw [hEv]; dsimp only; rw [hExt]; dsimp only; rw [hAr]; dsimp [CoreD]; rw [hLen]
          have hF := hCont.fwd (n' + 1)
          refine ⟨by rw [hRunEq]; exact hF.not_stuck,
                  by rw [hRunEq]; exact hF.not_exhausted,
                  by rw [hSubEq]; exact hF.subcalls_safe,
                  fun res tr' hEq => by rw [hRunEq] at hEq; exact hF.fwd_ret res tr' hEq,
                  fun code hEq => by rw [hRunEq] at hEq; exact hF.fwd_trap code hEq⟩
      bwd := fun k =>
        { bwd_ret := fun res tr' hM => by
            rcases (hCont.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
            cases n with
            | zero => nomatch hRun
            | succ n' =>
              refine ⟨n' + 1, ?_⟩
              change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
              rw [run_insts_cons_call_extern, hEv]; dsimp only; rw [hExt]; dsimp only
              rw [hAr]; dsimp [CoreD]; rw [hLen]
              exact hRun
          bwd_trap := fun code hM => by
            rcases (hCont.bwd k).bwd_trap code hM with ⟨n, hRun⟩
            cases n with
            | zero => nomatch hRun
            | succ n' =>
              refine ⟨n' + 1, ?_⟩
              change run_insts p (n' + 1) f fd b blk atIdx np nr d env _ s = _
              rw [run_insts_cons_call_extern, hEv]; dsimp only; rw [hExt]; dsimp only
              rw [hAr]; dsimp [CoreD]; rw [hLen]
              exact hRun } }

/-! ### 6.4 Block Entry, Function Entry, Loop Heads & `Nat.rec` SCC Recursors -/

/-- `translate_block`: entering block `b` of `fd` with `ps.length == blk.params.length`
    initializes its fixed-depth `Radix` environment and links to `blk.body`. -/
theorem translate_block {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (b : Nat) (blk : Block (CoreD Wo X)) (ps : List Val) (s : CoreTrace)
    {m : CoreModelComp}
    (hGetF : p.funs.get f = some fd)
    (hGetB : fd.blocks.getNat b = some blk)
    (hParams : Nat.beq ps.length blk.params.length = true)
    (hBody :
      let d := Radix.depthFor (ps.length + countBlockRes blk.body)
      TagLinks p (.insts f fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s) m) :
    TagLinks p (.block f b ps s) m := by
  dsimp only at hBody
  let d := Radix.depthFor (ps.length + countBlockRes blk.body)
  refine
    { mono := hBody.mono
      fwd := fun n => by
        cases n with
        | zero => exact TagLinksFwdAt.zero p _ _
        | succ n' =>
          have hRunEq :
              runCore p (n' + 1) (.block f b ps s) =
              runCore p (n' + 1) (.insts f fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s) := by
            change run_block p (n' + 1) f b ps s = _
            rw [run_block_succ, hGetF]; dsimp only; rw [hGetB]; dsimp only; rw [hParams]; rfl
          have hSubEq :
              subcallsReqCore p (progReq p) (n' + 1) (.block f b ps s) =
              subcallsReqCore p (progReq p) (n' + 1)
                (.insts f fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s) := by
            simp only [subcallsReqCore_succ, subcallsStep, enterBlockSubcallsStep]
            rw [hGetF]; dsimp only; rw [hGetB]; dsimp only; rw [hParams]
          have hF := hBody.fwd (n' + 1)
          refine ⟨by rw [hRunEq]; exact hF.not_stuck,
                  by rw [hRunEq]; exact hF.not_exhausted,
                  by rw [hSubEq]; exact hF.subcalls_safe,
                  fun res tr' hEq => by rw [hRunEq] at hEq; exact hF.fwd_ret res tr' hEq,
                  fun code hEq => by rw [hRunEq] at hEq; exact hF.fwd_trap code hEq⟩
      bwd := fun k =>
        { bwd_ret := fun res tr' hM => by
            rcases (hBody.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
            cases n with
            | zero => nomatch hRun
            | succ n' =>
              refine ⟨n' + 1, ?_⟩
              change run_block p (n' + 1) f b ps s = _
              rw [run_block_succ, hGetF]; dsimp only; rw [hGetB]; dsimp only; rw [hParams]; exact hRun
          bwd_trap := fun code hM => by
            rcases (hBody.bwd k).bwd_trap code hM with ⟨n, hRun⟩
            cases n with
            | zero => nomatch hRun
            | succ n' =>
              refine ⟨n' + 1, ?_⟩
              change run_block p (n' + 1) f b ps s = _
              rw [run_block_succ, hGetF]; dsimp only; rw [hGetB]; dsimp only; rw [hParams]; exact hRun } }

/-- `translate_fun_entry`: entering function `f` at `fd.entry` with `args.length == fd.arity`. -/
theorem translate_fun_entry {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fd : Fun (CoreD Wo X))
    (args : List Val) (s : CoreTrace) {m : CoreModelComp}
    (hGetF : p.funs.get f = some fd)
    (hArity : Nat.beq args.length fd.arity = true)
    (hEntry : TagLinks p (.block f fd.entry args s) m) :
    TagLinks p (.fun_ f args s) m where
  mono := hEntry.mono
  fwd := fun n => by
    cases n with
    | zero => exact TagLinksFwdAt.zero p _ _
    | succ n' =>
      have hRunEq :
          runCore p (n' + 1) (.fun_ f args s) =
          runCore p (n' + 1) (.block f fd.entry args s) := by
        change run_fun p (n' + 1) f args s = _
        rw [run_fun_succ, hGetF]; dsimp only; rw [hArity]; rfl
      have hSubEq :
          subcallsReqCore p (progReq p) (n' + 1) (.fun_ f args s) =
          subcallsReqCore p (progReq p) (n' + 1) (.block f fd.entry args s) := by
        simp only [subcallsReqCore_succ, subcallsStep]
        rw [hGetF]; dsimp only; rw [hArity]
      have hF := hEntry.fwd (n' + 1)
      refine ⟨by rw [hRunEq]; exact hF.not_stuck,
              by rw [hRunEq]; exact hF.not_exhausted,
              by rw [hSubEq]; exact hF.subcalls_safe,
              fun res tr' hEq => by rw [hRunEq] at hEq; exact hF.fwd_ret res tr' hEq,
              fun code hEq => by rw [hRunEq] at hEq; exact hF.fwd_trap code hEq⟩
  bwd := fun k =>
    { bwd_ret := fun res tr' hM => by
        rcases (hEntry.bwd k).bwd_ret res tr' hM with ⟨n, hRun⟩
        cases n with
        | zero => nomatch hRun
        | succ n' =>
          refine ⟨n' + 1, ?_⟩
          change run_fun p (n' + 1) f args s = _
          rw [run_fun_succ, hGetF]; dsimp only; rw [hArity]; exact hRun
      bwd_trap := fun code hM => by
        rcases (hEntry.bwd k).bwd_trap code hM with ⟨n, hRun⟩
        cases n with
        | zero => nomatch hRun
        | succ n' =>
          refine ⟨n' + 1, ?_⟩
          change run_fun p (n' + 1) f args s = _
          rw [run_fun_succ, hGetF]; dsimp only; rw [hArity]; exact hRun }

/-- `translate_loop_head`:
    Measure-bounded loop head recursor via pure `Nat.rec` (zero `WellFounded.fix`!).
    `Inv` conjoins the written `invariant` clauses and the elaborator-framed `frame` clauses;
    if every back-edge into `headBlk` preserves `Inv` and strictly decreases `measure ps s`,
    then `TagLinks` (plus intrinsic postcondition `Ens`) holds from every `Inv`-satisfying entry. -/
theorem translate_loop_head {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (headBlk : Nat)
    (Inv : List Val → CoreTrace → Prop)
    (Ens : List Val → CoreTrace → CoreModelRes → Prop)
    (measure : List Val → CoreTrace → Nat)
    (mLoop : List Val → CoreTrace → CoreModelComp)
    (hStep :
      ∀ (ps : List Val) (s : CoreTrace),
        Inv ps s →
        (∀ (ps' : List Val) (s' : CoreTrace),
          Inv ps' s' →
          measure ps' s' < measure ps s →
          TagLinks p (.block f headBlk ps' s') (mLoop ps' s') ∧
          (∀ k out, mLoop ps' s' k = some out → Ens ps' s' out)) →
        TagLinks p (.block f headBlk ps s) (mLoop ps s) ∧
        (∀ k out, mLoop ps s k = some out → Ens ps s out)) :
    ∀ (ps : List Val) (s : CoreTrace),
      Inv ps s →
      TagLinks p (.block f headBlk ps s) (mLoop ps s) ∧
      (∀ k out, mLoop ps s k = some out → Ens ps s out) := by
  have hBound :
      ∀ (bound : Nat) (ps : List Val) (s : CoreTrace),
        measure ps s ≤ bound →
        Inv ps s →
        TagLinks p (.block f headBlk ps s) (mLoop ps s) ∧
        (∀ k out, mLoop ps s k = some out → Ens ps s out) := by
    intro bound
    refine @Nat.rec
      (fun b => ∀ ps s, measure ps s ≤ b → Inv ps s →
        TagLinks p (.block f headBlk ps s) (mLoop ps s) ∧
        (∀ k out, mLoop ps s k = some out → Ens ps s out))
      ?_ ?_ bound
    · intro ps s hle hInv
      have h0 : measure ps s = 0 := Nat.eq_zero_of_le_zero hle
      exact hStep ps s hInv (fun _ _ _ hlt => by rw [h0] at hlt; nomatch hlt)
    · intro b ih ps s hle hInv
      cases Nat.eq_or_lt_of_le hle with
      | inr hlt => exact ih ps s (Nat.le_of_lt_succ hlt) hInv
      | inl hEq =>
        exact hStep ps s hInv (fun ps' s' hInv' hlt =>
          ih ps' s' (by omega) hInv')
  intro ps s hInv
  exact hBound (measure ps s) ps s (Nat.le_refl _) hInv

/-- `translate_scc_nat_rec`:
    Terminating mutually-recursive SCC recursor via pure `Nat.rec` over a shared `decreases`
    measure `measure f args s` (or nested `Nat.rec` for lexicographic tuples), carrying the
    SCC's intrinsic `ensures` (`Ens f args s out`) in the motive so recursive safety obligations
    can rely on recursive callees' `ensures` ("Recursion"). -/
theorem translate_scc_nat_rec {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X))
    (inScc : FunId → Bool)
    (Ens : FunId → List Val → CoreTrace → CoreModelRes → Prop)
    (measure : FunId → List Val → CoreTrace → Nat)
    (mScc : FunId → List Val → CoreTrace → CoreModelComp)
    (hStep :
      ∀ (f : FunId) (args : List Val) (s : CoreTrace),
        inScc f = true →
        progReq p f args s →
        (∀ (g : FunId) (gArgs : List Val) (gS : CoreTrace),
          inScc g = true →
          progReq p g gArgs gS →
          measure g gArgs gS < measure f args s →
          TagLinks p (.fun_ g gArgs gS) (mScc g gArgs gS) ∧
          (∀ k out, mScc g gArgs gS k = some out → Ens g gArgs gS out)) →
        TagLinks p (.fun_ f args s) (mScc f args s) ∧
        (∀ k out, mScc f args s k = some out → Ens f args s out)) :
    ∀ (f : FunId) (args : List Val) (s : CoreTrace),
      inScc f = true →
      progReq p f args s →
      TagLinks p (.fun_ f args s) (mScc f args s) ∧
      (∀ k out, mScc f args s k = some out → Ens f args s out) := by
  have hBound :
      ∀ (bound : Nat) (f : FunId) (args : List Val) (s : CoreTrace),
        measure f args s ≤ bound →
        inScc f = true →
        progReq p f args s →
        TagLinks p (.fun_ f args s) (mScc f args s) ∧
        (∀ k out, mScc f args s k = some out → Ens f args s out) := by
    intro bound
    refine @Nat.rec
      (fun b => ∀ f args s, measure f args s ≤ b → inScc f = true → progReq p f args s →
        TagLinks p (.fun_ f args s) (mScc f args s) ∧
        (∀ k out, mScc f args s k = some out → Ens f args s out))
      ?_ ?_ bound
    · intro f args s hle hIn hPre
      have h0 : measure f args s = 0 := Nat.eq_zero_of_le_zero hle
      exact hStep f args s hIn hPre (fun _ _ _ _ _ hlt => by rw [h0] at hlt; nomatch hlt)
    · intro b ih f args s hle hIn hPre
      cases Nat.eq_or_lt_of_le hle with
      | inr hlt => exact ih f args s (Nat.le_of_lt_succ hlt) hIn hPre
      | inl _ =>
        exact hStep f args s hIn hPre (fun g gArgs gS hInG hPreG hlt =>
          ih g gArgs gS (by omega) hInG hPreG)
  intro f args s hIn hPre
  exact hBound (measure f args s) f args s (Nat.le_refl _) hIn hPre

/-- `translate_div_scc_rec`:
    Fuel-indexed (`div`, without `decreases`) mutually-recursive SCC recursor using pure `Nat.rec`
    on Core fuel `n` for forward soundness and `Nat.rec` on model fuel `k` for backward soundness. -/
theorem translate_div_scc_rec {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X))
    (inScc : FunId → Bool)
    (mScc : FunId → List Val → CoreTrace → CoreModelComp)
    (hMono : ∀ f args s, inScc f = true → progReq p f args s → FuelMono (mScc f args s))
    (hFwdStep :
      ∀ (n : Nat),
        (∀ g gArgs gS, inScc g = true → progReq p g gArgs gS →
          TagLinksFwdAt p n (.fun_ g gArgs gS) (mScc g gArgs gS)) →
        ∀ f args s, inScc f = true → progReq p f args s →
          TagLinksFwdAt p (n + 1) (.fun_ f args s) (mScc f args s))
    (hBwdZero :
      ∀ f args s, inScc f = true → progReq p f args s →
        TagLinksBwdAt p 0 (.fun_ f args s) (mScc f args s))
    (hBwdStep :
      ∀ (k : Nat),
        (∀ g gArgs gS, inScc g = true → progReq p g gArgs gS →
          TagLinksBwdAt p k (.fun_ g gArgs gS) (mScc g gArgs gS)) →
        ∀ f args s, inScc f = true → progReq p f args s →
          TagLinksBwdAt p (k + 1) (.fun_ f args s) (mScc f args s)) :
    ∀ (f : FunId) (args : List Val) (s : CoreTrace),
      inScc f = true →
      progReq p f args s →
      TagLinks p (.fun_ f args s) (mScc f args s) := by
  have hAllFwd :
      ∀ (n : Nat) (f : FunId) (args : List Val) (s : CoreTrace),
        inScc f = true → progReq p f args s →
        TagLinksFwdAt p n (.fun_ f args s) (mScc f args s) :=
    @Nat.rec
      (fun n => ∀ f args s, inScc f = true → progReq p f args s →
        TagLinksFwdAt p n (.fun_ f args s) (mScc f args s))
      (fun f args s _ _ => TagLinksFwdAt.zero p (.fun_ f args s) (mScc f args s))
      (fun n ih f args s hIn hPre => hFwdStep n ih f args s hIn hPre)
  have hAllBwd :
      ∀ (k : Nat) (f : FunId) (args : List Val) (s : CoreTrace),
        inScc f = true → progReq p f args s →
        TagLinksBwdAt p k (.fun_ f args s) (mScc f args s) :=
    @Nat.rec
      (fun k => ∀ f args s, inScc f = true → progReq p f args s →
        TagLinksBwdAt p k (.fun_ f args s) (mScc f args s))
      hBwdZero
      (fun k ih f args s hIn hPre => hBwdStep k ih f args s hIn hPre)
  intro f args s hIn hPre
  exact
    { mono := hMono f args s hIn hPre
      fwd  := fun n => hAllFwd n f args s hIn hPre
      bwd  := fun k => hAllBwd k f args s hIn hPre }

/-! ## 7. Top-Level Model Link (`core_eq`, `core_eq_safe`) & `core_eq_safe_req` -/

/-- Explicit safe model link (`core_eq_safe_model p f m`):
    - `f` exists in `p.funs`;
    - From every `(args, tr)` satisfying `progReq p f args tr`, `TagLinks p (.fun_ f args tr) (m args tr)` holds;
    - Whenever `!fd.spec.contract.rows.has_trap()`, `m args tr` is trap-free (`ModelTrapFree`),
      reflecting that `f := f.gen(.., f.obs.safe)` has no trap branch. -/
structure core_eq_safe_model {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId)
    (m : List Val → CoreTrace → CoreModelComp) : Prop where
  fun_exists : ∃ fd, p.funs.get f = some fd
  links :
    ∀ (fd : Fun (CoreD Wo X)) (args : List Val) (tr : CoreTrace),
      p.funs.get f = some fd →
      args.length = fd.arity →
      progReq p f args tr →
      TagLinks p (.fun_ f args tr) (m args tr)
  trap_free_when_no_trap_row :
    ∀ (fd : Fun (CoreD Wo X)) (args : List Val) (tr : CoreTrace),
      p.funs.get f = some fd →
      args.length = fd.arity →
      fd.spec.contract.rows.has_trap = false →
      progReq p f args tr →
      ModelTrapFree (m args tr)

/-- Full model link (`core_eq_model p f m ens`):
    extends `core_eq_safe_model` with postcondition (`ObsPost` / `ensures`) satisfaction on
    every finished `.ok` outcome. -/
structure core_eq_model {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId)
    (m : List Val → CoreTrace → CoreModelComp)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop) : Prop
    extends core_eq_safe_model p f m where
  post_ok :
    ∀ (fd : Fun (CoreD Wo X)) (args : List Val) (tr : CoreTrace) (k : Nat)
      (res : List Val) (tr' : CoreTrace),
      p.funs.get f = some fd →
      args.length = fd.arity →
      progReq p f args tr →
      m args tr k = some (.ok (res, tr')) →
      ens args tr res tr'

/-- **`core_eq_safe`**:
    Function `f` in `p` is linked to a safe model `f.gen(.., f.obs.safe)`. -/
def core_eq_safe {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) : Prop :=
  ∃ m : List Val → CoreTrace → CoreModelComp,
    core_eq_safe_model p f m

/-- **`core_eq`**:
    Function `f` in `p` is linked to its full contracted model `f.gen(.., f.obs)`. -/
def core_eq {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId)
    (ens : List Val → CoreTrace → List Val → CoreTrace → Prop := fun _ _ _ _ => True) : Prop :=
  ∃ m : List Val → CoreTrace → CoreModelComp,
    core_eq_model p f m ens

/-- Every full `core_eq` immediately implies `core_eq_safe` (forgetting `ObsPost`). -/
theorem core_eq.to_safe {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    {ens : List Val → CoreTrace → List Val → CoreTrace → Prop}
    (h : core_eq p f ens) :
    core_eq_safe p f := by
  rcases h with ⟨m, hm⟩
  exact ⟨m,
    { fun_exists := hm.fun_exists
      links := hm.links
      trap_free_when_no_trap_row := hm.trap_free_when_no_trap_row }⟩

/-- **`core_eq_safe_req_of_safe`**:
    Already `core_eq_safe` (`ObsSafe` alone, without `ObsPost`!) delivers `safe_req p f a s`
    from `progReq p f a s` and arity match `a.length = fd.arity`: Core₀ is never `Stuck`,
    and every reached call at any depth satisfies its callee's `requires`. -/
theorem core_eq_safe_req_of_safe {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    (hSafeEq : core_eq_safe p f)
    {fd : Fun (CoreD Wo X)} {a : List Val} {s : CoreTrace}
    (hGet : p.funs.get f = some fd)
    (hArity : a.length = fd.arity)
    (hPre : progReq p f a s) :
    safe_req p f a s := by
  rcases hSafeEq with ⟨m, hm⟩
  have hLink := hm.links fd a s hGet hArity hPre
  refine (safe_req_iff p f a s).mpr ⟨hPre, ?_, ?_⟩
  · intro n
    exact (hLink.fwd n).not_stuck
  · intro n
    exact (hLink.fwd n).subcalls_safe

/-- **`core_eq_safe_req`**:
    A function whose model link `core_eq` holds runs requirement-safely (`safe_req p f a s`)
    from every `pre`-satisfying, arity-matching initial configuration `(a, s)`. -/
theorem core_eq_safe_req {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    {ens : List Val → CoreTrace → List Val → CoreTrace → Prop}
    (hEq : core_eq p f ens)
    {fd : Fun (CoreD Wo X)} {a : List Val} {s : CoreTrace}
    (hGet : p.funs.get f = some fd)
    (hArity : a.length = fd.arity)
    (hPre : progReq p f a s) :
    safe_req p f a s :=
  core_eq_safe_req_of_safe hEq.to_safe hGet hArity hPre

end
end Pcb
