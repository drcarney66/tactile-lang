/-
  pcb/lean/NoTrap.lean
  Lean 4.35 metatheory for `NoTrap` & `no_trap_of_core_eq`.

  Proves that any `wf` Core function without a `trap` row in its contract (`!rows.has_trap`)
  whose safe model link `core_eq_safe` holds never traps at any site `s` from any
  requirement-safe (`safe_req`) or `pre`-satisfying (`progReq`) initial configuration,
  plus site-specific `no_trap_of_core_eq_trap_fn` for `trap` functions and `Fact`/`Cites`
  discharge bridges for `Sim` and `Inst`.

  the kernel data rules:
  - Zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`.
-/
import pcb.lean.Model

namespace Pcb
noncomputable section

/-! ## 1. Boolean Non-`trap` Contract Check -/

/-- Decidable check that function `f` exists in `p` and its contract has no `trap` row
    (`!fd.spec.contract.rows.has_trap`). -/
def funNoTrapRow {Wo : Oracle} {X : Exts} (p : Prog (CoreD Wo X)) (f : FunId) : Bool :=
  match p.funs.get f with
  | some fd => !fd.spec.contract.rows.has_trap
  | none    => false

theorem funNoTrapRow_spec {Wo : Oracle} {X : Exts} {p : Prog (CoreD Wo X)} {f : FunId}
    (h : funNoTrapRow p f = true) :
    ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false := by
  intro fd hGet
  unfold funNoTrapRow at h
  rw [hGet] at h; dsimp only at h
  cases hHas : fd.spec.contract.rows.has_trap
  · rfl
  · rw [hHas] at h; nomatch h

/-! ## 2. `no_trap_of_core_eq` -/

/-- Extract the existence of `fd` in `p.funs` from `wf p f = true`. -/
theorem wf_fun_exists {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    (hWf : wf p f = true) :
    ∃ fd, p.funs.get f = some fd := by
  unfold wf at hWf
  simp only [Bool.and_eq_true] at hWf
  cases hGet : p.funs.get f with
  | none =>
    rw [hGet] at hWf
    nomatch hWf.2
  | some fd =>
    exact ⟨fd, rfl⟩

/-- If `run_fun p m f a tr = some (.Trapped code)` and `p.funs.get f = some fd`,
    then `a.length = fd.arity` (otherwise `runStep` returns `some .Stuck`). -/
theorem run_fun_trapped_arity {D : Dialect} {p : Prog D} {m : Nat} {f : FunId}
    {fd : Fun D} {a : List D.Val} {tr : D.St} {code : TrapCode}
    (hGet : p.funs.get f = some fd)
    (hRun : run_fun p m f a tr = some (.Trapped code)) :
    a.length = fd.arity := by
  cases m with
  | zero =>
    unfold run_fun runCore at hRun
    nomatch hRun
  | succ m' =>
    unfold run_fun runCore runStep at hRun
    dsimp only at hRun
    rw [hGet] at hRun
    dsimp only at hRun
    cases hEq : Nat.beq a.length fd.arity with
    | true => exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [hEq] at hRun
      nomatch hRun

/-- **`no_trap_any_code_of_core_eq`**:
    A well-formed (`wf p f = true`) non-`trap` Core function with `core_eq_safe p f`
    never ends in `.Trapped code` (at any site or callee) from any `safe_req p f a tr` state. -/
theorem no_trap_any_code_of_core_eq {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId)
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p f) :
    ∀ (a : List Val) (tr : CoreTrace) (m : Nat) (code : TrapCode),
      safe_req p f a tr →
      run_fun p m f a tr ≠ some (.Trapped code) := by
  intro a tr m code hSafe hRun
  have hPre : progReq p f a tr := safe_req_entry_req hSafe
  rcases wf_fun_exists hWf with ⟨fd, hGetF⟩
  have hArity : a.length = fd.arity := run_fun_trapped_arity hGetF hRun
  rcases hSafeEq with ⟨model, hModel⟩
  have hLink : TagLinks p (.fun_ f a tr) (model a tr) := hModel.links fd a tr hGetF hArity hPre
  have hTF : ModelTrapFree (model a tr) :=
    hModel.trap_free_when_no_trap_row fd a tr hGetF hArity (hNoTrapRow fd hGetF) hPre
  rcases (hLink.fwd m).fwd_trap code hRun with ⟨k, hk⟩
  exact hTF k code hk

/-- **`no_trap_of_core_eq`**:
    A well-formed (`wf p f = true`) non-`trap` function `f` (`!fd.spec.contract.rows.has_trap`)
    whose safe model link `core_eq_safe p f` holds satisfies `no_trap p { «fun» := f, site := s }`
    at every site `s` of `f`. -/
theorem no_trap_of_core_eq {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (s : Nat)
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p f) :
    no_trap p { «fun» := f, site := s } := by
  intro a tr m kind hSafe
  exact no_trap_any_code_of_core_eq p f hWf hNoTrapRow hSafeEq
    a tr m { kind := kind, «fun» := f, site := s } hSafe

/-- Boolean-hygiene variant of `no_trap_of_core_eq` taking `funNoTrapRow p f = true`. -/
theorem no_trap_of_core_eq_bool {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (s : Nat)
    (hWf : wf p f = true)
    (hNoTrap : funNoTrapRow p f = true)
    (hSafeEq : core_eq_safe p f) :
    no_trap p { «fun» := f, site := s } :=
  no_trap_of_core_eq p f s hWf (funNoTrapRow_spec hNoTrap) hSafeEq

/-- Full-model corollary: `core_eq p f ens` implies `no_trap p { «fun» := f, site := s }`
    for any `wf` non-`trap` function `f`. -/
theorem no_trap_of_full_core_eq {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (s : Nat)
    {ens : List Val → CoreTrace → List Val → CoreTrace → Prop}
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hEq : core_eq p f ens) :
    no_trap p { «fun» := f, site := s } :=
  no_trap_of_core_eq p f s hWf hNoTrapRow hEq.to_safe

/-- Direct `pre`-to-no-trap corollary combining `core_eq_safe_req_of_safe` and `no_trap_of_core_eq`:
    from `progReq p f a tr` and `a.length = fd.arity`, `run_fun p m f a tr` never traps at site `s`. -/
theorem no_trap_from_pre {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (s : Nat)
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p f)
    {fd : Fun (CoreD Wo X)} {a : List Val} {tr : CoreTrace}
    (hGet : p.funs.get f = some fd)
    (hArity : a.length = fd.arity)
    (hPre : progReq p f a tr) (m : Nat) (kind : TrapKind) :
    run_fun p m f a tr ≠ some (.Trapped { kind := kind, «fun» := f, site := s }) :=
  no_trap_of_core_eq p f s hWf hNoTrapRow hSafeEq a tr m kind
    (core_eq_safe_req_of_safe hSafeEq hGet hArity hPre)

/-- **`no_trap_of_core_eq_trap_fn`**:
    For a `trap` function `f` whose explicit safe model `model` (`core_eq_safe_model p f model`)
    is proved not to trap at site `s` (`out.trap_site ≠ some s`), `no_trap` still holds
    at `{ «fun» := f, site := s }`, allowing the backend to elide the check at `s` while keeping
    checked checks at other sites. -/
theorem no_trap_of_core_eq_trap_fn {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (s : Nat)
    {model : List Val → CoreTrace → CoreModelComp}
    (hWf : wf p f = true)
    (hModel : core_eq_safe_model p f model)
    (hSiteSafe : ∀ (a : List Val) (tr : CoreTrace) (k : Nat) (out : CoreModelRes),
      progReq p f a tr →
      model a tr k = some out →
      out.trap_site ≠ some s) :
    no_trap p { «fun» := f, site := s } := by
  rcases wf_fun_exists hWf with ⟨fd, hGetF⟩
  intro a tr m kind hSafe hRun
  have hPre : progReq p f a tr := safe_req_entry_req hSafe
  have hArity : a.length = fd.arity := run_fun_trapped_arity hGetF hRun
  have hLink : TagLinks p (.fun_ f a tr) (model a tr) := hModel.links fd a tr hGetF hArity hPre
  rcases (hLink.fwd m).fwd_trap { kind := kind, «fun» := f, site := s } hRun with ⟨k, hk⟩
  exact hSiteSafe a tr k (.trap { kind := kind, «fun» := f, site := s }) hPre hk rfl

/-! ## 3. `Fact` & `Cites` Discharge Bridges -/

/-- `CoreD`-specialized `Fact` unfolding for `NoTrap` (`instFactNoTrap` from `Sim.lean`). -/
@[simp] theorem core_fact_notrap_holds {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (nt : NoTrap) :
    Fact.holds (A := CoreD Wo X) p fid nt ↔ no_trap p nt :=
  Iff.rfl

/-- `CoreD`-specialized `Fact` unfolding for `FactUse` (`instFactUse` from `Sim.lean`). -/
@[simp] theorem core_fact_use_holds {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fu : FactUse) :
    Fact.holds (A := CoreD Wo X) p fid fu ↔ no_trap p { «fun» := fid, site := fu.site } :=
  Iff.rfl

/-- Discharge `Fact.holds p f { «fun» := f, site := s }` directly from `no_trap_of_core_eq`. -/
theorem fact_notrap_of_core_eq {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (s : Nat)
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p f) :
    Fact.holds (A := CoreD Wo X) p f ({ «fun» := f, site := s } : NoTrap) :=
  no_trap_of_core_eq p f s hWf hNoTrapRow hSafeEq

/-- Discharge `Fact.holds p f fu` for any `fu : FactUse` on a non-`trap` `wf` function with `core_eq_safe`. -/
theorem fact_use_of_core_eq {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (fu : FactUse)
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p f) :
    Fact.holds (A := CoreD Wo X) p f fu :=
  no_trap_of_core_eq p f fu.site hWf hNoTrapRow hSafeEq

/-- Helper: `List.all p xs = true` implies `p x = true` for every `x ∈ xs`. -/
theorem all_mem_of_list_all {α : Type} {pred : α → Bool} :
    ∀ {xs : List α}, xs.all pred = true → ∀ x, x ∈ xs → pred x = true
  | [], _, _, hMem => nomatch hMem
  | y :: ys, hAll, x, hMem => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    cases hMem with
    | head => exact hAll.1
    | tail _ hTail => exact all_mem_of_list_all hAll.2 x hTail

/-- Discharge program-scoped `cites_hold_prog E p f c` from `no_trap_of_core_eq` (for `c.facts`)
    and `rule_check` (for `c.rules`). -/
theorem cites_hold_prog_of_core_eq {Wo : Oracle} {X : Exts}
    (E : SymEnv) (p : Prog (CoreD Wo X)) (f : FunId) (c : Cites)
    (hWf : wf p f = true)
    (hNoTrapRow : ∀ fd, p.funs.get f = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p f)
    (hRules : c.rules.all rule_check = true) :
    cites_hold_prog (A := CoreD Wo X) E p f c := by
  refine ⟨?_, ?_⟩
  · intro fu _
    exact fact_use_of_core_eq p f fu hWf hNoTrapRow hSafeEq
  · intro r hMem
    exact rule_check_sound E r (all_mem_of_list_all hRules r hMem)

/-- Discharge `cites_hold E fa c` when `c.facts = []` and all `c.rules` pass `rule_check`. -/
theorem cites_hold_of_no_facts {A : Dialect} [DialectReq A]
    (E : SymEnv) (fa : Fun A) (c : Cites)
    (hEmpty : c.facts = [])
    (hRules : c.rules.all rule_check = true) :
    cites_hold (A := A) E fa c := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ fu hMem
    rw [hEmpty] at hMem
    nomatch hMem
  · intro r hMem
    exact rule_check_sound E r (all_mem_of_list_all hRules r hMem)

end
end Pcb
