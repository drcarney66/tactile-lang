/- The drift check of `kernel/spec` against lean4lean (the version pinned in flake.nix).

`tools/mirror/check.sh` exports the spec unit (`tlc kernel/tl.toml --file spec/{level,expr,env,typing}.tl`),
or with `--extract` the whole kernel unit, and elaborates this file with it. Lean's kernel replays the
unit (`Load.lean`), then every mirrored tl definition is proved equal to the lean4lean definition it
stands for: a changed definition no longer proves. `tl_coverage` at the end requires every inductive
and definition of the spec to be mirrored (a theorem `TlMirror.<name>_mirror`, with no axiom beyond
Lean's three standard ones) or to be listed as tl-only or as pending, so a new definition cannot go
unchecked. `tl` names are unqualified here; lean4lean names are written `Lean4Lean.…`. -/
import Load
import Coverage
import Lean4Lean.Theory.VLevel
import Lean4Lean.Theory.VExpr
import Lean4Lean.Theory.VExpr.Telescope
import Lean4Lean.Theory.Typing.Basic
import Lean4Lean.Theory.Typing.Env
import Lean4Lean.Theory.Typing.Lemmas
import Lean4Lean.Theory.Typing.Pattern
import Lean4Lean.Theory.VDecl
import Lean4Lean.Theory.Inductive.AddInduct
import Lean4Lean.Verify.Typing.Expr

tl_unit "TL_MIRROR_UNIT"

set_option autoImplicit false

open TactileUnit_tl_toml

namespace TlMirror

/-! ## The list helpers the export generates for `Seq` -/

theorem _list_len_mirror : @_list_len = @List.length := by
  funext α l
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem _list_getD_mirror : @_list_getD = @List.getD := by
  funext α l i d
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem _list_foldl_mirror (α β : Type) (f : β → α → β) (b : β) (l : List α) :
    _list_foldl α β f b l = l.foldl f b := by
  induction l generalizing b with
  | nil => rfl
  | cons x _ ih => exact ih (f b x)

theorem _list_snoc_mirror (α : Type) (l : List α) (x : α) : _list_snoc α l x = l ++ [x] := rfl

theorem _list_tail_mirror (α : Type) (l : List α) : _list_tail α l = l.tail := by cases l <;> rfl

theorem _list_drop_mirror (α : Type) (n : Nat) (l : List α) : _list_drop α n l = l.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show _list_tail α (_list_drop α n l) = _
    rw [_list_tail_mirror, ih, List.tail_drop]

theorem _list_take_mirror (α : Type) (n : Nat) (l : List α) : _list_take α n l = l.take n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x t => exact congrArg (x :: ·) (ih t)

theorem _list_map_mirror (α β : Type) (f : α → β) (l : List α) : _list_map α β f l = l.map f := by
  induction l with
  | nil => rfl
  | cons x _ ih => exact congrArg (f x :: ·) ih

theorem _nat_max_mirror : _nat_max = Nat.max := rfl

theorem _inst_dec_not_mirror (p : Prop) (h : Decidable p) : _inst_dec_not p h = @instDecidableNot p h :=
  Subsingleton.elim _ _

/-- Pointwise statements over indices are statements over members. -/
theorem forall_getD {α : Type} (P : α → Prop) (d : α) :
    ∀ l : List α, (∀ i, i < l.length → P (l.getD i d)) ↔ ∀ x ∈ l, P x
  | [] => ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | x :: t => by
    rw [List.forall_mem_cons, ← forall_getD P d t]
    refine ⟨fun H => ⟨H 0 (Nat.succ_pos _), fun i h => H (i + 1) (Nat.succ_lt_succ h)⟩, fun H i h => ?_⟩
    cases i with
    | zero => exact H.1
    | succ i => exact H.2 i (Nat.lt_of_succ_lt_succ h)

/-! ## Levels (`Theory/VLevel.lean`) -/

noncomputable def toLevel : VLevel → Lean4Lean.VLevel
  | .zero => .zero
  | .succ l => .succ (toLevel l)
  | .max a b => .max (toLevel a) (toLevel b)
  | .imax a b => .imax (toLevel a) (toLevel b)
  | .param i => .param i

noncomputable def ofLevel : Lean4Lean.VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (ofLevel l)
  | .max a b => .max (ofLevel a) (ofLevel b)
  | .imax a b => .imax (ofLevel a) (ofLevel b)
  | .param i => .param i

theorem VLevel_mirror :
    (∀ l : VLevel, ofLevel (toLevel l) = l) ∧ ∀ l : Lean4Lean.VLevel, toLevel (ofLevel l) = l := by
  constructor
  · intro l
    induction l with
    | zero => rfl
    | succ _ ih => exact congrArg _ ih
    | max _ _ iha ihb => exact congr (congrArg _ iha) ihb
    | imax _ _ iha ihb => exact congr (congrArg _ iha) ihb
    | param _ => rfl
  · intro l
    induction l with
    | zero => rfl
    | succ _ ih => exact congrArg _ ih
    | max _ _ iha ihb => exact congr (congrArg _ iha) ihb
    | imax _ _ iha ihb => exact congr (congrArg _ iha) ihb
    | param _ => rfl

theorem nat_max_mirror : nat_max = Nat.max := rfl

theorem nat_imax_mirror : nat_imax = Lean.Nat.imax := rfl

theorem seq_nat_get_or_mirror (ls : List Nat) (i : Nat) : seq_nat_get_or ls i = ls.getD i 0 := by
  show (if i < _list_len Nat ls then _list_getD Nat ls i 0 else 0) = _
  rw [_list_len_mirror, _list_getD_mirror]
  split
  · rfl
  · next h => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem getD_toLevel (ls : List VLevel) (i : Nat) :
    toLevel (ls.getD i .zero) = (ls.map toLevel).getD i .zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ls[i]? <;> rfl

theorem seq_level_get_or_mirror (ls : List VLevel) (i : Nat) :
    toLevel (seq_level_get_or ls i) = (ls.map toLevel).getD i .zero := by
  rw [← getD_toLevel]
  congr 1
  show (if i < _list_len VLevel ls then _list_getD VLevel ls i .zero else .zero) = _
  rw [_list_len_mirror, _list_getD_mirror]
  split
  · rfl
  · next h => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem VLevel.WF_mirror (l : VLevel) (n : Nat) : VLevel.WF l n ↔ Lean4Lean.VLevel.WF n (toLevel l) := by
  induction l with
  | zero => exact Iff.rfl
  | succ _ ih => exact ih
  | max _ _ iha ihb => exact and_congr iha ihb
  | imax _ _ iha ihb => exact and_congr iha ihb
  | param _ => exact Iff.rfl

theorem VLevel.eval_mirror (l : VLevel) (ls : List Nat) :
    VLevel.eval l ls = Lean4Lean.VLevel.eval ls (toLevel l) := by
  induction l with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih
  | max _ _ iha ihb => exact congr (congrArg Nat.max iha) ihb
  | imax _ _ iha ihb => exact congr (congrArg Lean.Nat.imax iha) ihb
  | param i => exact seq_nat_get_or_mirror ls i

theorem VLevel.LE_mirror (a b : VLevel) : VLevel.LE a b ↔ (toLevel a).LE (toLevel b) := by
  show (∀ ls, VLevel.eval a ls ≤ VLevel.eval b ls) ↔ ∀ ls, (toLevel a).eval ls ≤ (toLevel b).eval ls
  simp only [VLevel.eval_mirror]

theorem VLevel.Equiv_mirror (a b : VLevel) : VLevel.Equiv a b ↔ (toLevel a).Equiv (toLevel b) := by
  show (∀ ls, VLevel.eval a ls = VLevel.eval b ls) ↔ (toLevel a).eval = (toLevel b).eval
  rw [funext_iff]
  simp only [VLevel.eval_mirror]

theorem VLevel.IsNeverZero_mirror (a : VLevel) :
    VLevel.IsNeverZero a ↔ (toLevel a).IsNeverZero := by
  show (∀ ls, ¬VLevel.eval a ls = 0) ↔ ∀ ls, (toLevel a).eval ls ≠ 0
  simp only [VLevel.eval_mirror, ne_eq]

theorem VLevel.inst_mirror (l : VLevel) (ls : List VLevel) :
    toLevel (VLevel.inst l ls) = Lean4Lean.VLevel.inst (ls.map toLevel) (toLevel l) := by
  induction l with
  | zero => rfl
  | succ _ ih => exact congrArg _ ih
  | max _ _ iha ihb => exact congr (congrArg _ iha) ihb
  | imax _ _ iha ihb => exact congr (congrArg _ iha) ihb
  | param i => exact seq_level_get_or_mirror ls i

theorem VLevel.params_mirror (n : Nat) : (VLevel.params n).map toLevel = Lean4Lean.VLevel.params n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (VLevel.params n ++ [VLevel.param n]).map toLevel = (List.range (n + 1)).map .param
    rw [List.map_append, ih, List.range_succ, List.map_append]
    rfl

/-! The four helpers below name `List` expressions that lean4lean writes inline. -/

theorem levels_eval_mirror (ls : List VLevel) (ns : List Nat) :
    levels_eval ls ns = (ls.map toLevel).map (Lean4Lean.VLevel.eval ns) := by
  induction ls with
  | nil => rfl
  | cons x t ih =>
    show VLevel.eval x ns :: levels_eval t ns = _
    rw [VLevel.eval_mirror, ih]
    rfl

theorem levels_inst_mirror (us ls : List VLevel) :
    (levels_inst us ls).map toLevel = (us.map toLevel).map (Lean4Lean.VLevel.inst (ls.map toLevel)) := by
  induction us with
  | nil => rfl
  | cons x t ih => exact congr (congrArg _ (VLevel.inst_mirror x ls)) ih

theorem levels_wf_mirror (ls : List VLevel) (U : Nat) :
    levels_wf ls U ↔ ∀ l ∈ ls.map toLevel, l.WF U := by
  show (∀ i, i < _list_len VLevel ls → VLevel.WF (_list_getD VLevel ls i .zero) U) ↔ _
  simp only [_list_len_mirror, _list_getD_mirror, VLevel.WF_mirror, List.forall_mem_map]
  exact forall_getD (fun l => (toLevel l).WF U) .zero ls

theorem levels_equiv_mirror (a b : List VLevel) :
    levels_equiv a b ↔ List.Forall₂ (· ≈ ·) (a.map toLevel) (b.map toLevel) := by
  show (_list_len VLevel a = _list_len VLevel b ∧ ∀ i, i < _list_len VLevel a →
      VLevel.Equiv (_list_getD VLevel a i .zero) (_list_getD VLevel b i .zero)) ↔ _
  simp only [_list_len_mirror, _list_getD_mirror, VLevel.Equiv_mirror]
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨fun _ => .nil, fun _ => ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
    | cons _ _ => exact ⟨fun h => (Nat.noConfusion h.1), fun h => nomatch h⟩
  | cons x a ih =>
    cases b with
    | nil => exact ⟨fun h => (Nat.noConfusion h.1), fun h => nomatch h⟩
    | cons y b =>
      rw [List.map_cons, List.map_cons, List.forall₂_cons, ← ih b]
      refine ⟨fun ⟨h, H⟩ => ⟨H 0 (Nat.succ_pos _), Nat.succ.inj h, fun i hi => H (i + 1) (Nat.succ_lt_succ hi)⟩,
        fun ⟨h0, h, H⟩ => ⟨congrArg Nat.succ h, fun i hi => ?_⟩⟩
      cases i with
      | zero => exact h0
      | succ i => exact H i (Nat.lt_of_succ_lt_succ hi)

/-! ## Names

`VName` is `Lean.Name`, constructor for constructor, with the same `String` payload. -/

noncomputable def toName : VName → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (toName p) s
  | .num p i => .num (toName p) i

noncomputable def ofName : Lean.Name → VName
  | .anonymous => .anonymous
  | .str p s => .str (ofName p) s
  | .num p i => .num (ofName p) i

theorem toName_ofName (n : Lean.Name) : toName (ofName n) = n := by
  induction n with
  | anonymous => rfl
  | str p s ih => exact congrArg (Lean.Name.str · s) ih
  | num p i ih => exact congrArg (Lean.Name.num · i) ih

theorem ofName_toName (v : VName) : ofName (toName v) = v := by
  induction v with
  | anonymous => rfl
  | str p s ih => exact congrArg (VName.str · s) ih
  | num p i ih => exact congrArg (VName.num · i) ih

theorem VName_mirror : (∀ n : Lean.Name, toName (ofName n) = n) ∧ ∀ v : VName, ofName (toName v) = v :=
  ⟨toName_ofName, ofName_toName⟩

theorem eq_name_mirror : toName eq_name = `Eq := rfl
theorem quot_name_mirror : toName quot_name = `Quot := rfl
theorem quot_mk_name_mirror : toName quot_mk_name = `Quot.mk := rfl
theorem quot_lift_name_mirror : toName quot_lift_name = `Quot.lift := rfl
theorem quot_ind_name_mirror : toName quot_ind_name = `Quot.ind := rfl
theorem quot_sound_name_mirror : toName quot_sound_name = `Quot.sound := rfl
theorem propext_name_mirror : toName propext_name = `propext := rfl

/-! ## Expressions (`Theory/VExpr.lean`, `Theory/VExpr/Telescope.lean`) -/

noncomputable def toExpr : VExpr → Lean4Lean.VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (toLevel u)
  | .«r#const» c us => .const (toName c) (us.map toLevel)
  | .app f a => .app (toExpr f) (toExpr a)
  | .proj s i e => .proj (toName s) i (toExpr e)
  | .lam t b => .lam (toExpr t) (toExpr b)
  | .forallE t b => .forallE (toExpr t) (toExpr b)

noncomputable def ofExpr : Lean4Lean.VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (ofLevel u)
  | .const c us => .«r#const» (ofName c) (us.map ofLevel)
  | .app f a => .app (ofExpr f) (ofExpr a)
  | .proj s i e => .proj (ofName s) i (ofExpr e)
  | .lam t b => .lam (ofExpr t) (ofExpr b)
  | .forallE t b => .forallE (ofExpr t) (ofExpr b)

theorem toExpr_ofExpr (e : Lean4Lean.VExpr) : toExpr (ofExpr e) = e := by
  induction e with
  | bvar _ => rfl
  | sort u => exact congrArg _ (VLevel_mirror.2 u)
  | const c us =>
    have h : (us.map ofLevel).map toLevel = us := by
      induction us with
      | nil => rfl
      | cons u us ih => exact congr (congrArg _ (VLevel_mirror.2 u)) ih
    exact congr (congrArg _ (toName_ofName c)) h
  | app _ _ ihf iha => exact congr (congrArg _ ihf) iha
  | proj s i _ ih => exact congr (congrArg (Lean4Lean.VExpr.proj · i) (toName_ofName s)) ih
  | lam _ _ iht ihb => exact congr (congrArg _ iht) ihb
  | forallE _ _ iht ihb => exact congr (congrArg _ iht) ihb

theorem VExpr_mirror (e : Lean4Lean.VExpr) : ∃ t : VExpr, toExpr t = e := ⟨ofExpr e, toExpr_ofExpr e⟩

theorem ofExpr_toExpr (e : VExpr) : ofExpr (toExpr e) = e := by
  induction e with
  | bvar _ => rfl
  | sort u => exact congrArg _ (VLevel_mirror.1 u)
  | «r#const» c us =>
    have h : (us.map toLevel).map ofLevel = us := by
      induction us with
      | nil => rfl
      | cons u us ih => exact congr (congrArg _ (VLevel_mirror.1 u)) ih
    exact congr (congrArg _ (ofName_toName c)) h
  | app _ _ ihf iha => exact congr (congrArg _ ihf) iha
  | proj s i _ ih => exact congr (congrArg (VExpr.proj · i) (ofName_toName s)) ih
  | lam _ _ iht ihb => exact congr (congrArg _ iht) ihb
  | forallE _ _ iht ihb => exact congr (congrArg _ iht) ihb

theorem toExpr_inj {a b : VExpr} (h : toExpr a = toExpr b) : a = b := by
  rw [← ofExpr_toExpr a, h, ofExpr_toExpr]

theorem map_ofExpr_toExpr (l : List VExpr) : (l.map toExpr).map ofExpr = l := by
  induction l with
  | nil => rfl
  | cons e _ ih => exact congr (congrArg _ (ofExpr_toExpr e)) ih

theorem liftVar_mirror (n i k : Nat) : liftVar n i k = Lean4Lean.liftVar n i k := rfl

theorem VExpr.mkApps_mirror (f : VExpr) (args : List VExpr) :
    toExpr (VExpr.mkApps f args) = Lean4Lean.VExpr.mkApps (toExpr f) (args.map toExpr) := by
  induction args generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (.app f a)

theorem VExpr.liftN_mirror (e : VExpr) (n k : Nat) :
    toExpr (VExpr.liftN e n k) = Lean4Lean.VExpr.liftN n (toExpr e) k := by
  induction e generalizing k with
  | bvar _ => rfl
  | sort _ => rfl
  | «r#const» _ _ => rfl
  | app _ _ ihf iha => exact congr (congrArg _ (ihf k)) (iha k)
  | proj _ _ _ ih => exact congrArg _ (ih k)
  | lam _ _ iht ihb => exact congr (congrArg _ (iht k)) (ihb (k + 1))
  | forallE _ _ iht ihb => exact congr (congrArg _ (iht k)) (ihb (k + 1))

theorem VExpr.lift_mirror (e : VExpr) : toExpr (VExpr.lift e) = (toExpr e).lift :=
  VExpr.liftN_mirror e 1 0

theorem VExpr.ClosedN_mirror (e : VExpr) (k : Nat) : VExpr.ClosedN e k ↔ (toExpr e).ClosedN k := by
  induction e generalizing k with
  | bvar _ => exact Iff.rfl
  | sort _ => exact Iff.rfl
  | «r#const» _ _ => exact Iff.rfl
  | app _ _ ihf iha => exact and_congr (ihf k) (iha k)
  | proj _ _ _ ih => exact ih k
  | lam _ _ iht ihb => exact and_congr (iht k) (ihb (k + 1))
  | forallE _ _ iht ihb => exact and_congr (iht k) (ihb (k + 1))

theorem VExpr.instL_mirror (e : VExpr) (ls : List VLevel) :
    toExpr (VExpr.instL e ls) = (toExpr e).instL (ls.map toLevel) := by
  induction e with
  | bvar _ => rfl
  | sort u => exact congrArg _ (VLevel.inst_mirror u ls)
  | «r#const» _ us => exact congrArg _ (levels_inst_mirror us ls)
  | app _ _ ihf iha => exact congr (congrArg _ ihf) iha
  | proj _ _ _ ih => exact congrArg _ ih
  | lam _ _ iht ihb => exact congr (congrArg _ iht) ihb
  | forallE _ _ iht ihb => exact congr (congrArg _ iht) ihb

theorem VExpr.LevelWF_mirror (e : VExpr) (U : Nat) : VExpr.LevelWF e U ↔ (toExpr e).LevelWF U := by
  induction e with
  | bvar _ => exact Iff.rfl
  | sort u => exact VLevel.WF_mirror u U
  | «r#const» _ us => exact levels_wf_mirror us U
  | app _ _ ihf iha => exact and_congr ihf iha
  | proj _ _ _ ih => exact ih
  | lam _ _ iht ihb => exact and_congr iht ihb
  | forallE _ _ iht ihb => exact and_congr iht ihb

theorem VExpr.instVar_mirror (i : Nat) (e : VExpr) (k : Nat) :
    toExpr (VExpr.instVar i e k) = Lean4Lean.VExpr.instVar i (toExpr e) k := by
  show toExpr (if i < k then .bvar i else if i = k then VExpr.liftN e k 0 else .bvar (i - 1)) =
    if i < k then .bvar i else if i = k then Lean4Lean.VExpr.liftN k (toExpr e) 0 else .bvar (i - 1)
  by_cases h₁ : i < k
  · rw [ite_eq_left h₁, ite_eq_left h₁]; rfl
  · rw [ite_eq_right h₁, ite_eq_right h₁]
    by_cases h₂ : i = k
    · rw [ite_eq_left h₂, ite_eq_left h₂]; exact VExpr.liftN_mirror e k 0
    · rw [ite_eq_right h₂, ite_eq_right h₂]; rfl

theorem VExpr.instN_mirror (e a : VExpr) (k : Nat) :
    toExpr (VExpr.instN e a k) = (toExpr e).inst (toExpr a) k := by
  induction e generalizing k with
  | bvar i => exact VExpr.instVar_mirror i a k
  | sort _ => rfl
  | «r#const» _ _ => rfl
  | app _ _ ihf iha => exact congr (congrArg _ (ihf k)) (iha k)
  | proj _ _ _ ih => exact congrArg _ (ih k)
  | lam _ _ iht ihb => exact congr (congrArg _ (iht k)) (ihb (k + 1))
  | forallE _ _ iht ihb => exact congr (congrArg _ (iht k)) (ihb (k + 1))

theorem VExpr.inst_mirror (e a : VExpr) : toExpr (VExpr.inst e a) = (toExpr e).inst (toExpr a) :=
  VExpr.instN_mirror e a 0

theorem VExpr.insts_mirror (e : VExpr) (as : List VExpr) :
    toExpr (VExpr.insts e as) = (toExpr e).insts (as.map toExpr) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    show toExpr (VExpr.inst (VExpr.insts e as) a) = ((toExpr e).insts (as.map toExpr)).inst (toExpr a)
    rw [VExpr.inst_mirror, ih]

theorem VExpr.wrapLams_mirror (ds : List VExpr) (b : VExpr) :
    toExpr (VExpr.wrapLams ds b) = Lean4Lean.VExpr.wrapLams (ds.map toExpr) (toExpr b) := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

theorem VExpr.wrapForalls_mirror (ds : List VExpr) (b : VExpr) :
    toExpr (VExpr.wrapForalls ds b) = Lean4Lean.VExpr.wrapForalls (ds.map toExpr) (toExpr b) := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

/-! ## Constants and definitional equations (`Theory/VEnv.lean`, `Theory/VDecl.lean`) -/

/-! ## Context lookup (`Theory/Typing/Basic.lean`) -/

theorem ofExpr_lift (e : Lean4Lean.VExpr) : ofExpr e.lift = VExpr.lift (ofExpr e) :=
  toExpr_inj (by rw [toExpr_ofExpr, VExpr.lift_mirror, toExpr_ofExpr])

theorem lookup_of_lean4lean {Γ : List Lean4Lean.VExpr} {i : Nat} {A : Lean4Lean.VExpr}
    (h : Lean4Lean.Lookup Γ i A) : Lookup (Γ.map ofExpr) i (ofExpr A) := by
  induction h with
  | zero => rw [ofExpr_lift]; exact .zero _ _
  | succ _ ih => rw [ofExpr_lift]; exact .succ _ _ _ _ ih

theorem Lookup_mirror (ctx : List VExpr) (i : Nat) (ty : VExpr) :
    Lookup ctx i ty ↔ Lean4Lean.Lookup (ctx.map toExpr) i (toExpr ty) := by
  constructor
  · intro h
    induction h with
    | zero a rest => rw [VExpr.lift_mirror]; exact .zero
    | succ rest n b a _ ih => rw [VExpr.lift_mirror]; exact .succ ih
  · intro h
    have := lookup_of_lean4lean h
    rwa [map_ofExpr_toExpr, ofExpr_toExpr] at this

noncomputable def toVConstant (c : VConstant) : Lean4Lean.VConstant := ⟨c.1, toExpr c.2⟩

noncomputable def toVDefEq (d : VDefEq) : Lean4Lean.VDefEq := ⟨d.1, toExpr d.2, toExpr d.3, toExpr d.4⟩

noncomputable def toVConstVal (c : VConstVal) : Lean4Lean.VConstVal := ⟨toVConstant c.1, toName c.2⟩

noncomputable def toVDefVal (d : VDefVal) : Lean4Lean.VDefVal := ⟨toVConstVal d.1, toExpr d.2⟩

theorem VConstant_mirror (c : Lean4Lean.VConstant) : ∃ t : VConstant, toVConstant t = c :=
  ⟨⟨c.uvars, ofExpr c.type⟩, congrArg (Lean4Lean.VConstant.mk c.uvars) (toExpr_ofExpr c.type)⟩

theorem VDefEq_mirror (d : Lean4Lean.VDefEq) : ∃ t : VDefEq, toVDefEq t = d := by
  refine ⟨⟨d.uvars, ofExpr d.lhs, ofExpr d.rhs, ofExpr d.type⟩, ?_⟩
  show Lean4Lean.VDefEq.mk d.uvars (toExpr (ofExpr d.lhs)) (toExpr (ofExpr d.rhs)) (toExpr (ofExpr d.type)) = d
  rw [toExpr_ofExpr, toExpr_ofExpr, toExpr_ofExpr]

theorem VConstVal_mirror (c : Lean4Lean.VConstVal) : ∃ t : VConstVal, toVConstVal t = c := by
  obtain ⟨t, ht⟩ := VConstant_mirror c.toVConstant
  refine ⟨⟨t, ofName c.name⟩, ?_⟩
  show Lean4Lean.VConstVal.mk (toVConstant t) (toName (ofName c.name)) = c
  rw [ht, toName_ofName]

theorem VDefVal_mirror (d : Lean4Lean.VDefVal) : ∃ t : VDefVal, toVDefVal t = d := by
  obtain ⟨t, ht⟩ := VConstVal_mirror d.toVConstVal
  refine ⟨⟨t, ofExpr d.value⟩, ?_⟩
  show Lean4Lean.VDefVal.mk (toVConstVal t) (toExpr (ofExpr d.value)) = d
  rw [ht, toExpr_ofExpr]

theorem VDefVal.toDefEq_mirror (v : VDefVal) : toVDefEq (VDefVal.toDefEq v) = (toVDefVal v).toDefEq := by
  show Lean4Lean.VDefEq.mk (toVDefVal v).uvars
      (.const (toVDefVal v).name ((VLevel.params (toVDefVal v).uvars).map toLevel))
      (toVDefVal v).value (toVDefVal v).type = _
  rw [VLevel.params_mirror]
  rfl

/-! ## Projections (`Theory/ProjectionInfo.lean`, `Theory/ProjectionFieldType.lean`) -/

noncomputable def toOption {α : Type} : TactileUnit_tl_toml.Option α → _root_.Option α
  | .none _ => .none
  | .some _ a => .some a

noncomputable def ofOption {α : Type} : _root_.Option α → TactileUnit_tl_toml.Option α
  | .none => .none _
  | .some a => .some _ a

theorem eq_ofExpr_of_toOption {o : TactileUnit_tl_toml.Option VExpr} {a : Lean4Lean.VExpr}
    (h : (toOption o).map toExpr = some a) : o = .some _ (ofExpr a) := by
  cases o with
  | none => cases h
  | some b =>
    simp only [toOption, Option.map_some, Option.some.injEq] at h
    rw [← h, ofExpr_toExpr]

theorem map_toLevel_ofLevel (ls : List Lean4Lean.VLevel) : (ls.map ofLevel).map toLevel = ls := by
  induction ls with
  | nil => rfl
  | cons l _ ih => exact congr (congrArg _ (VLevel_mirror.2 l)) ih

theorem map_toExpr_ofExpr (l : List Lean4Lean.VExpr) : (l.map ofExpr).map toExpr = l := by
  induction l with
  | nil => rfl
  | cons e _ ih => exact congr (congrArg _ (toExpr_ofExpr e)) ih

noncomputable def toProjectionInfo (i : VProjectionInfo) : Lean4Lean.VProjectionInfo :=
  ⟨i.1, i.2, i.3, toLevel i.4, toName i.5, toExpr i.6⟩

noncomputable def ofProjectionInfo (i : Lean4Lean.VProjectionInfo) : VProjectionInfo :=
  ⟨i.uvars, i.nparams, i.nindices, ofLevel i.resultLevel, ofName i.ctorName, ofExpr i.ctorType⟩

theorem toProjectionInfo_ofProjectionInfo (i : Lean4Lean.VProjectionInfo) :
    toProjectionInfo (ofProjectionInfo i) = i := by
  cases i
  simp only [toProjectionInfo, ofProjectionInfo, VLevel_mirror.2, toName_ofName, toExpr_ofExpr]

theorem VProjectionInfo_mirror (i : Lean4Lean.VProjectionInfo) : ∃ t : VProjectionInfo, toProjectionInfo t = i :=
  ⟨_, toProjectionInfo_ofProjectionInfo i⟩

theorem VProjectionEntry_mirror (e : Lean4Lean.VProjectionEntry) :
    ∃ t : VProjectionEntry, (⟨toName t.1, toProjectionInfo t.2⟩ : Lean4Lean.VProjectionEntry) = e := by
  cases e with
  | mk n i =>
    refine ⟨⟨ofName n, ofProjectionInfo i⟩, ?_⟩
    show (⟨toName (ofName n), toProjectionInfo (ofProjectionInfo i)⟩ : Lean4Lean.VProjectionEntry) = ⟨n, i⟩
    rw [toName_ofName, toProjectionInfo_ofProjectionInfo]

theorem VExpr.forallArity_mirror (e : VExpr) : VExpr.forallArity e = (toExpr e).forallArity := by
  induction e with
  | forallE _ _ _ ih => exact congrArg (· + 1) ih
  | _ => rfl

theorem VProjectionInfo.numFields_mirror (i : VProjectionInfo) :
    VProjectionInfo.numFields i = (toProjectionInfo i).numFields := by
  show (if i.2 ≤ VExpr.forallArity i.6 then VExpr.forallArity i.6 - i.2 else 0) = (toExpr i.6).forallArity - i.2
  rw [VExpr.forallArity_mirror]
  split <;> omega

theorem instantiateProjectionParameters_mirror (ty : VExpr) (params : List VExpr) :
    (toOption (instantiateProjectionParameters ty params)).map toExpr =
      Lean4Lean.VProjectionInfo.instantiateProjectionParameters (toExpr ty) (params.map toExpr) := by
  induction params generalizing ty with
  | nil => rfl
  | cons a t ih =>
    cases ty with
    | forallE d b =>
      show (toOption (instantiateProjectionParameters (VExpr.inst b a) t)).map toExpr =
        Lean4Lean.VProjectionInfo.instantiateProjectionParameters ((toExpr b).inst (toExpr a)) (t.map toExpr)
      rw [ih, VExpr.inst_mirror]
    | _ => rfl

theorem instantiateProjectionFields_mirror (s : VName) (major : VExpr) (wanted current fuel : Nat) (ty : VExpr) :
    (toOption (instantiateProjectionFields s major wanted current fuel ty)).map toExpr =
      Lean4Lean.VProjectionInfo.instantiateProjectionFields (toName s) (toExpr major) wanted current fuel (toExpr ty) := by
  induction fuel generalizing current ty with
  | zero => rfl
  | succ n ih =>
    cases ty with
    | forallE d b =>
      show (toOption (if wanted = current then TactileUnit_tl_toml.Option.some VExpr d else
          instantiateProjectionFields s major wanted (current + 1) n (VExpr.inst b (.proj s current major)))).map toExpr =
        if wanted = current then some (toExpr d) else
          Lean4Lean.VProjectionInfo.instantiateProjectionFields (toName s) (toExpr major) wanted (current + 1) n
            ((toExpr b).inst (.proj (toName s) current (toExpr major)))
      split
      · rfl
      · rw [ih, VExpr.inst_mirror]
        rfl
    | _ => rfl

theorem VProjectionInfo.fieldType_mirror (i : VProjectionInfo) (s : VName) (levels : List VLevel)
    (params : List VExpr) (index : Nat) (major : VExpr) :
    (toOption (VProjectionInfo.fieldType i s levels params index major)).map toExpr =
      (toProjectionInfo i).fieldType (toName s) (levels.map toLevel) (params.map toExpr) index (toExpr major) := by
  unfold VProjectionInfo.fieldType Lean4Lean.VProjectionInfo.fieldType
  have hp := instantiateProjectionParameters_mirror (VExpr.instL i.6 levels) params
  rw [VExpr.instL_mirror] at hp
  simp only [_list_len_mirror, toProjectionInfo, List.length_map, bne_iff_ne, Bool.or_eq_true]
  split
  · rfl
  · rw [← hp]
    cases instantiateProjectionParameters (VExpr.instL i.6 levels) params with
    | none => rfl
    | some a => exact instantiateProjectionFields_mirror _ _ _ _ _ _

theorem proj_fields_toExpr (s : VName) (e : VExpr) (n : Nat) :
    (proj_fields s e n).map toExpr = (List.range n).map fun i => Lean4Lean.VExpr.proj (toName s) i (toExpr e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (_list_snoc VExpr (proj_fields s e n) (VExpr.proj s n e)).map toExpr = _
    rw [_list_snoc_mirror, List.map_append, ih, List.range_succ, List.map_append]
    rfl

/-! ## Patterns (`Theory/Typing/Pattern.lean`)

lean4lean's `Path`, `RHS p` and `Check p` depend on the pattern; tl's are plain types, with
`Pattern.Path`, `PatRHS.WF` and `PatCheck.WF` saying which values belong to a pattern. `ofPath`,
`ofRHS` and `ofCheck` embed lean4lean's, onto exactly those values. -/

theorem map_ofLevel_toLevel (ls : List VLevel) : (ls.map toLevel).map ofLevel = ls := by
  induction ls with
  | nil => rfl
  | cons l _ ih => exact congr (congrArg _ (VLevel_mirror.1 l)) ih

noncomputable def toPattern : Pattern → Lean4Lean.Pattern
  | .«r#const» c => .const (toName c)
  | .app f a => .app (toPattern f) (toPattern a)
  | .var f => .var (toPattern f)

noncomputable def ofPattern : Lean4Lean.Pattern → Pattern
  | .const c => .«r#const» (ofName c)
  | .app f a => .app (ofPattern f) (ofPattern a)
  | .var f => .var (ofPattern f)

theorem toPattern_ofPattern (p : Lean4Lean.Pattern) : toPattern (ofPattern p) = p := by
  induction p with
  | const c => exact congrArg Lean4Lean.Pattern.const (toName_ofName c)
  | app _ _ ihf iha => exact congr (congrArg _ ihf) iha
  | var _ ih => exact congrArg _ ih

theorem ofPattern_toPattern (p : Pattern) : ofPattern (toPattern p) = p := by
  induction p with
  | «r#const» c => exact congrArg Pattern.«r#const» (ofName_toName c)
  | app _ _ ihf iha => exact congr (congrArg _ ihf) iha
  | var _ ih => exact congrArg _ ih

theorem Pattern_mirror :
    (∀ p : Lean4Lean.Pattern, toPattern (ofPattern p) = p) ∧ ∀ p : Pattern, ofPattern (toPattern p) = p :=
  ⟨toPattern_ofPattern, ofPattern_toPattern⟩

theorem ofPattern_inj {p q : Lean4Lean.Pattern} (h : ofPattern p = ofPattern q) : p = q := by
  rw [← toPattern_ofPattern p, h, toPattern_ofPattern]

noncomputable def ofPath : (p : Lean4Lean.Pattern) → p.Path → PatPath
  | .const _, x => nomatch x
  | .app f _, .inl y => .inl (ofPath f y)
  | .app _ a, .inr y => .inr (ofPath a y)
  | .var _, none => .none
  | .var f, some y => .some (ofPath f y)

/-- The partial inverse of `ofPath p`. -/
noncomputable def toPath? : (p : Lean4Lean.Pattern) → PatPath → _root_.Option p.Path
  | .const _, _ => none
  | .app f _, .inl y => (toPath? f y).map Sum.inl
  | .app _ a, .inr y => (toPath? a y).map Sum.inr
  | .app _ _, _ => none
  | .var _, .none => some none
  | .var f, .some y => (toPath? f y).map some
  | .var _, _ => none

theorem toPath?_ofPath : ∀ (p : Lean4Lean.Pattern) (x : p.Path), toPath? p (ofPath p x) = some x
  | .const _, x => nomatch x
  | .app f _, .inl y => by
    show (toPath? f (ofPath f y)).map Sum.inl = _
    rw [toPath?_ofPath f y]; rfl
  | .app _ a, .inr y => by
    show (toPath? a (ofPath a y)).map Sum.inr = _
    rw [toPath?_ofPath a y]; rfl
  | .var _, none => rfl
  | .var f, some y => by
    show (toPath? f (ofPath f y)).map some = _
    rw [toPath?_ofPath f y]; rfl

theorem ofPath_inj {p : Lean4Lean.Pattern} {x y : p.Path} (h : ofPath p x = ofPath p y) : x = y := by
  have := congrArg (toPath? p) h
  rw [toPath?_ofPath, toPath?_ofPath] at this
  exact Option.some.inj this

theorem Pattern.Path_mirror (p : Lean4Lean.Pattern) (y : PatPath) :
    Pattern.Path (ofPattern p) y ↔ ∃ x, ofPath p x = y := by
  induction p generalizing y with
  | const c => exact ⟨False.elim, fun ⟨x, _⟩ => nomatch x⟩
  | app f a ihf iha =>
    cases y with
    | inl y =>
      refine (ihf y).trans ⟨fun ⟨x, h⟩ => ⟨.inl x, congrArg PatPath.inl h⟩, fun ⟨x, h⟩ => ?_⟩
      cases x with
      | inl x => injection h with h; exact ⟨x, h⟩
      | inr x => cases h
    | inr y =>
      refine (iha y).trans ⟨fun ⟨x, h⟩ => ⟨.inr x, congrArg PatPath.inr h⟩, fun ⟨x, h⟩ => ?_⟩
      cases x with
      | inl x => cases h
      | inr x => injection h with h; exact ⟨x, h⟩
    | none => exact ⟨False.elim, fun ⟨x, h⟩ => by cases x <;> cases h⟩
    | some y => exact ⟨False.elim, fun ⟨x, h⟩ => by cases x <;> cases h⟩
  | var f ih =>
    cases y with
    | inl y => exact ⟨False.elim, fun ⟨x, h⟩ => by cases x <;> cases h⟩
    | inr y => exact ⟨False.elim, fun ⟨x, h⟩ => by cases x <;> cases h⟩
    | none => exact ⟨fun _ => ⟨none, rfl⟩, fun _ => trivial⟩
    | some y =>
      refine (ih y).trans ⟨fun ⟨x, h⟩ => ⟨some x, congrArg PatPath.some h⟩, fun ⟨x, h⟩ => ?_⟩
      cases x with
      | none => cases h
      | some x => injection h with h; exact ⟨x, h⟩

/-- lean4lean's hole values of a match as tl's, `none` off the pattern's holes. -/
noncomputable def holes (p : Lean4Lean.Pattern) (m2 : p.Path → Lean4Lean.VExpr) :
    PatPath → TactileUnit_tl_toml.Option VExpr :=
  fun y => ofOption ((toPath? p y).map fun x => ofExpr (m2 x))

theorem holes_ofPath (p : Lean4Lean.Pattern) (m2 : p.Path → Lean4Lean.VExpr) (x : p.Path) :
    holes p m2 (ofPath p x) = .some _ (ofExpr (m2 x)) := by
  show ofOption ((toPath? p (ofPath p x)).map fun x => ofExpr (m2 x)) = _
  rw [toPath?_ofPath]
  rfl

theorem holes_const_mirror (c : Lean.Name) (g : (Lean4Lean.Pattern.const c).Path → Lean4Lean.VExpr) :
    holes (.const c) g = holes_const := by
  funext y
  cases y <;> rfl

theorem holes_var_mirror (f : Lean4Lean.Pattern) (g : f.Path → Lean4Lean.VExpr) (a : Lean4Lean.VExpr) :
    holes (.var f) (·.elim a g) = holes_var (holes f g) (ofExpr a) := by
  funext y
  cases y with
  | inl _ => rfl
  | inr _ => rfl
  | none => rfl
  | some y =>
    show ofOption (((toPath? f y).map some).map fun x => ofExpr (x.elim a g)) =
      ofOption ((toPath? f y).map fun x => ofExpr (g x))
    cases toPath? f y <;> rfl

theorem holes_app_mirror (f a : Lean4Lean.Pattern) (g1 : f.Path → Lean4Lean.VExpr) (g2 : a.Path → Lean4Lean.VExpr) :
    holes (.app f a) (Sum.elim g1 g2) = holes_app (holes f g1) (holes a g2) := by
  funext y
  cases y with
  | inl y =>
    show ofOption (((toPath? f y).map Sum.inl).map fun x => ofExpr (Sum.elim g1 g2 x)) =
      ofOption ((toPath? f y).map fun x => ofExpr (g1 x))
    cases toPath? f y <;> rfl
  | inr y =>
    show ofOption (((toPath? a y).map Sum.inr).map fun x => ofExpr (Sum.elim g1 g2 x)) =
      ofOption ((toPath? a y).map fun x => ofExpr (g2 x))
    cases toPath? a y <;> rfl
  | none => rfl
  | some _ => rfl

theorem matches_of_lean4lean {p : Lean4Lean.Pattern} {e : Lean4Lean.VExpr} {m1 : List Lean4Lean.VLevel}
    {m2 : p.Path → Lean4Lean.VExpr} (h : p.Matches e m1 m2) :
    Matches (ofPattern p) (ofExpr e) (m1.map ofLevel) (holes p m2) := by
  induction h with
  | const => rw [holes_const_mirror]; exact .«r#const» _ _
  | var _ ih => rw [holes_var_mirror]; exact .var _ _ _ _ _ ih
  | app _ _ ih1 ih2 => rw [holes_app_mirror]; exact .app _ _ _ _ _ _ _ _ ih1 ih2

theorem matches_to_lean4lean {p : Pattern} {e : VExpr} {m1 : List VLevel}
    {g : PatPath → TactileUnit_tl_toml.Option VExpr} (h : Matches p e m1 g) :
    ∃ m2, (toPattern p).Matches (toExpr e) (m1.map toLevel) m2 ∧ g = holes (toPattern p) m2 := by
  induction h with
  | «r#const» _ _ => exact ⟨_, .const, (holes_const_mirror _ _).symm⟩
  | var f _ _ _ ae _ ih =>
    obtain ⟨m2, hm, rfl⟩ := ih
    exact ⟨_, .var hm, ((holes_var_mirror (toPattern f) m2 (toExpr ae)).trans (by rw [ofExpr_toExpr])).symm⟩
  | app _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    obtain ⟨g1, hm1, rfl⟩ := ih1
    obtain ⟨g2, hm2, rfl⟩ := ih2
    exact ⟨_, .app hm1 hm2, (holes_app_mirror _ _ _ _).symm⟩

theorem Matches_mirror (p : Lean4Lean.Pattern) (e : VExpr) (m1 : List VLevel)
    (g : PatPath → TactileUnit_tl_toml.Option VExpr) :
    Matches (ofPattern p) e m1 g ↔ ∃ m2, p.Matches (toExpr e) (m1.map toLevel) m2 ∧ g = holes p m2 := by
  constructor
  · intro h
    have := matches_to_lean4lean h
    rw [toPattern_ofPattern] at this
    exact this
  · rintro ⟨m2, hm, rfl⟩
    have := matches_of_lean4lean hm
    rwa [ofExpr_toExpr, map_ofLevel_toLevel] at this

noncomputable def ofRHS (p : Lean4Lean.Pattern) : p.RHS → PatRHS
  | .fixed c _ => .fixed (ofExpr c)
  | .app f a => .app (ofRHS p f) (ofRHS p a)
  | .var x => .var (ofPath p x)

theorem PatRHS_mirror (p : Lean4Lean.Pattern) (r s : p.RHS) (h : ofRHS p r = ofRHS p s) : r = s := by
  induction r generalizing s with
  | fixed c _ =>
    cases s with
    | fixed d _ =>
      injection h with h
      have := congrArg toExpr h
      rw [toExpr_ofExpr, toExpr_ofExpr] at this
      subst this
      rfl
    | app _ _ => cases h
    | var _ => cases h
  | app _ _ ihf iha =>
    cases s with
    | app g b =>
      injection h with h1 h2
      rw [ihf g h1, iha b h2]
    | fixed _ _ => cases h
    | var _ => cases h
  | var x =>
    cases s with
    | var y =>
      injection h with h
      rw [ofPath_inj h]
    | fixed _ _ => cases h
    | app _ _ => cases h

theorem PatRHS.WF_mirror (p : Lean4Lean.Pattern) (r : PatRHS) :
    PatRHS.WF r (ofPattern p) ↔ ∃ r' : p.RHS, ofRHS p r' = r := by
  constructor
  · intro h
    induction r with
    | fixed c => exact ⟨.fixed (toExpr c) ((VExpr.ClosedN_mirror _ _).1 h), congrArg PatRHS.fixed (ofExpr_toExpr c)⟩
    | app _ _ ihf iha =>
      obtain ⟨f, rfl⟩ := ihf h.1
      obtain ⟨a, rfl⟩ := iha h.2
      exact ⟨.app f a, rfl⟩
    | var x =>
      obtain ⟨y, rfl⟩ := (Pattern.Path_mirror p x).1 h
      exact ⟨.var y, rfl⟩
  · rintro ⟨r', rfl⟩
    induction r' with
    | fixed c hc =>
      show VExpr.ClosedN (ofExpr c) 0
      rw [VExpr.ClosedN_mirror, toExpr_ofExpr]
      exact hc
    | app _ _ ihf iha => exact ⟨ihf, iha⟩
    | var x => exact (Pattern.Path_mirror p _).2 ⟨x, rfl⟩

theorem PatRHS.apply_mirror (p : Lean4Lean.Pattern) (r : p.RHS) (m1 : List VLevel)
    (m2 : p.Path → Lean4Lean.VExpr) :
    toExpr (PatRHS.apply (ofRHS p r) m1 (holes p m2)) = r.apply (m1.map toLevel) m2 := by
  induction r with
  | fixed c _ =>
    show toExpr (VExpr.instL (ofExpr c) m1) = c.instL (m1.map toLevel)
    rw [VExpr.instL_mirror, toExpr_ofExpr]
  | app _ _ ihf iha => exact congr (congrArg _ ihf) iha
  | var x =>
    show toExpr (hole_value (holes p m2 (ofPath p x))) = m2 x
    rw [holes_ofPath]
    exact toExpr_ofExpr _

theorem PatRHS.Uses_mirror (p : Lean4Lean.Pattern) (r : p.RHS) (y : PatPath) :
    PatRHS.Uses (ofRHS p r) y ↔ ∃ x, r.Uses x ∧ ofPath p x = y := by
  induction r with
  | fixed c _ => exact ⟨False.elim, fun ⟨_, h, _⟩ => h.elim⟩
  | app f a ihf iha =>
    show PatRHS.Uses (ofRHS p f) y ∨ PatRHS.Uses (ofRHS p a) y ↔ ∃ x, (f.Uses x ∨ a.Uses x) ∧ ofPath p x = y
    rw [ihf, iha]
    exact ⟨fun h => h.elim (fun ⟨x, h, e⟩ => ⟨x, .inl h, e⟩) (fun ⟨x, h, e⟩ => ⟨x, .inr h, e⟩),
      fun ⟨x, h, e⟩ => h.imp (fun h => ⟨x, h, e⟩) (fun h => ⟨x, h, e⟩)⟩
  | var z =>
    show y = ofPath p z ↔ ∃ x, x = z ∧ ofPath p x = y
    exact ⟨fun h => ⟨z, rfl, h.symm⟩, fun ⟨_, h, e⟩ => by rw [← e, h]⟩

theorem PatRHS.Generic_mirror (p : Lean4Lean.Pattern) (r : p.RHS) (m2 : p.Path → Lean4Lean.VExpr) (n : Nat) :
    PatRHS.Generic (ofRHS p r) (holes p m2) n ↔ r.Generic m2 n := by
  have hole : ∀ x i, holes p m2 (ofPath p x) = .some _ (.bvar i) ↔ m2 x = .bvar i := fun x i => by
    rw [holes_ofPath]
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    injection h with h
    have := congrArg toExpr h
    rwa [toExpr_ofExpr] at this
  have holes_inj : ∀ x y, holes p m2 (ofPath p x) = holes p m2 (ofPath p y) ↔ m2 x = m2 y := fun x y => by
    rw [holes_ofPath, holes_ofPath]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    injection h with h
    have := congrArg toExpr h
    rwa [toExpr_ofExpr, toExpr_ofExpr] at this
  have uses : ∀ x, r.Uses x → PatRHS.Uses (ofRHS p r) (ofPath p x) := fun x h =>
    (PatRHS.Uses_mirror _ _ _).2 ⟨x, h, rfl⟩
  have used : ∀ y, PatRHS.Uses (ofRHS p r) y → ∃ x, r.Uses x ∧ ofPath p x = y := fun y =>
    (PatRHS.Uses_mirror _ _ _).1
  show ((∀ y, PatRHS.Uses (ofRHS p r) y → ∃ i, i < n ∧ holes p m2 y = .some _ (.bvar i)) ∧
      ∀ y z, (PatRHS.Uses (ofRHS p r) y ∧ PatRHS.Uses (ofRHS p r) z) ∧ holes p m2 y = holes p m2 z → y = z) ∧
    (∀ i, i < n → ∃ y, PatRHS.Uses (ofRHS p r) y ∧ holes p m2 y = .some _ (.bvar i)) ↔
    (∀ x, r.Uses x → ∃ i, i < n ∧ m2 x = .bvar i) ∧ (∀ x y, r.Uses x → r.Uses y → m2 x = m2 y → x = y) ∧
      (∀ i, i < n → ∃ x, r.Uses x ∧ m2 x = .bvar i)
  refine and_assoc.trans (and_congr ⟨fun h x hx => ?_, fun h y hy => ?_⟩
    (and_congr ⟨fun h x y hx hy he => ?_, fun h y z ⟨⟨hy, hz⟩, he⟩ => ?_⟩
      (forall_congr' fun i => imp_congr_right fun _ => ⟨fun ⟨y, hy, hi⟩ => ?_, fun ⟨x, hx, hi⟩ => ?_⟩)))
  · obtain ⟨i, hi, e⟩ := h _ (uses x hx)
    exact ⟨i, hi, (hole x i).1 e⟩
  · obtain ⟨x, hx, rfl⟩ := used y hy
    obtain ⟨i, hi, e⟩ := h x hx
    exact ⟨i, hi, (hole x i).2 e⟩
  · exact ofPath_inj (h _ _ ⟨⟨uses x hx, uses y hy⟩, (holes_inj x y).2 he⟩)
  · obtain ⟨x, hx, rfl⟩ := used y hy
    obtain ⟨w, hw, rfl⟩ := used z hz
    rw [h x w hx hw ((holes_inj x w).1 he)]
  · obtain ⟨x, hx, rfl⟩ := used y hy
    exact ⟨x, hx, (hole x i).1 hi⟩
  · exact ⟨_, uses x hx, (hole x i).2 hi⟩

theorem TemplateHeaded_mirror (p : Lean4Lean.Pattern) (r : p.RHS) :
    TemplateHeaded (ofRHS p r) ↔ r.TemplateHeaded := by
  have to_lean4lean : ∀ t, TemplateHeaded t → ∀ r : p.RHS, ofRHS p r = t → r.TemplateHeaded := by
    intro t ht
    induction ht with
    | lam dom body =>
      intro r e
      cases r with
      | fixed c _ =>
        injection e with e
        have := congrArg toExpr e
        rw [toExpr_ofExpr] at this
        subst this
        exact .lam
      | app _ _ => cases e
      | var _ => cases e
    | app _ _ _ ih =>
      intro r e
      cases r with
      | app g _ =>
        injection e with e1 _
        exact .app (ih g e1)
      | fixed _ _ => cases e
      | var _ => cases e
  refine ⟨fun h => to_lean4lean _ h r rfl, fun h => ?_⟩
  induction h with
  | lam => exact .lam _ _
  | app _ ih => exact .app _ _ ih

noncomputable def ofCheck (p : Lean4Lean.Pattern) : p.Check → PatCheck
  | .true => .«r#true»
  | .defeq a b rest => .defeq (ofRHS p a) (ofRHS p b) (ofCheck p rest)
  | .nonzero l rest => .nonzero (ofLevel l) (ofCheck p rest)

theorem PatCheck_mirror (p : Lean4Lean.Pattern) (c d : p.Check) (h : ofCheck p c = ofCheck p d) : c = d := by
  induction c generalizing d with
  | true =>
    cases d with
    | true => rfl
    | defeq _ _ _ => cases h
    | nonzero _ _ => cases h
  | defeq _ _ _ ih =>
    cases d with
    | defeq x y rest =>
      injection h with h1 h2 h3
      rw [PatRHS_mirror p _ x h1, PatRHS_mirror p _ y h2, ih rest h3]
    | true => cases h
    | nonzero _ _ => cases h
  | nonzero l _ ih =>
    cases d with
    | nonzero m rest =>
      injection h with h1 h2
      have := congrArg toLevel h1
      rw [VLevel_mirror.2, VLevel_mirror.2] at this
      rw [this, ih rest h2]
    | true => cases h
    | defeq _ _ _ => cases h

theorem PatCheck.WF_mirror (p : Lean4Lean.Pattern) (c : PatCheck) :
    PatCheck.WF c (ofPattern p) ↔ ∃ c' : p.Check, ofCheck p c' = c := by
  constructor
  · intro h
    induction c with
    | «r#true» => exact ⟨.true, rfl⟩
    | defeq a b _ ih =>
      obtain ⟨x, rfl⟩ := (PatRHS.WF_mirror p a).1 h.1.1
      obtain ⟨y, rfl⟩ := (PatRHS.WF_mirror p b).1 h.1.2
      obtain ⟨rest, rfl⟩ := ih h.2
      exact ⟨.defeq x y rest, rfl⟩
    | nonzero l _ ih =>
      obtain ⟨rest, rfl⟩ := ih h
      exact ⟨.nonzero (toLevel l) rest, congrArg (PatCheck.nonzero · (ofCheck p rest)) (VLevel_mirror.1 l)⟩
  · rintro ⟨c', rfl⟩
    induction c' with
    | true => trivial
    | defeq a b _ ih => exact ⟨⟨(PatRHS.WF_mirror p _).2 ⟨a, rfl⟩, (PatRHS.WF_mirror p _).2 ⟨b, rfl⟩⟩, ih⟩
    | nonzero _ _ ih => exact ih

noncomputable def toTriple (c : VPatCheck) : Lean4Lean.VExpr × Lean4Lean.VExpr × Lean4Lean.VExpr :=
  (toExpr c.1, toExpr c.2, toExpr c.3)

noncomputable def ofTriple (t : Lean4Lean.VExpr × Lean4Lean.VExpr × Lean4Lean.VExpr) : VPatCheck :=
  ⟨ofExpr t.1, ofExpr t.2.1, ofExpr t.2.2⟩

theorem map_toTriple_ofTriple (l : List (Lean4Lean.VExpr × Lean4Lean.VExpr × Lean4Lean.VExpr)) :
    (l.map ofTriple).map toTriple = l := by
  induction l with
  | nil => rfl
  | cons t _ ih =>
    refine congr (congrArg _ ?_) ih
    show (toExpr (ofExpr t.1), toExpr (ofExpr t.2.1), toExpr (ofExpr t.2.2)) = t
    rw [toExpr_ofExpr, toExpr_ofExpr, toExpr_ofExpr]

theorem PatCheck.Realizes_mirror (p : Lean4Lean.Pattern) (ck : p.Check) (m1 : List VLevel)
    (m2 : p.Path → Lean4Lean.VExpr) (chk : List VPatCheck) :
    PatCheck.Realizes (ofCheck p ck) m1 (holes p m2) chk ↔ ck.Realizes (m1.map toLevel) m2 (chk.map toTriple) := by
  have side : ∀ (r : p.RHS) (e : VExpr), e = PatRHS.apply (ofRHS p r) m1 (holes p m2) ↔
      toExpr e = r.apply (m1.map toLevel) m2 := fun r e => by
    rw [← PatRHS.apply_mirror]
    exact ⟨congrArg toExpr, toExpr_inj⟩
  induction ck generalizing chk with
  | true =>
    show _list_len VPatCheck chk = 0 ↔ _
    rw [_list_len_mirror]
    cases chk with
    | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => (Nat.noConfusion h), False.elim⟩
  | defeq a b _ ih =>
    cases chk with
    | nil => exact ⟨fun h => (h.1.1.1 rfl).elim, False.elim⟩
    | cons t ts =>
      refine Iff.trans ?_ (and_congr (side a t.1) (and_congr (side b t.2) (ih ts)))
      refine ⟨fun h => ⟨h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨fun h => Nat.noConfusion h, h.1⟩, h.2.1⟩, h.2.2⟩⟩
  | nonzero _ _ _ => exact Iff.rfl

/-- lean4lean's rule `pats p r` as tl's. -/
noncomputable def ofRule (p : Lean4Lean.Pattern) (r : p.RHS × p.Check) : VPatRule :=
  ⟨ofPattern p, ofRHS p r.1, ofCheck p r.2⟩

theorem ofRule_inj {p q : Lean4Lean.Pattern} {r : p.RHS × p.Check} {s : q.RHS × q.Check}
    (h : ofRule p r = ofRule q s) : ∃ e : p = q, e ▸ r = s := by
  have hp : p = q := ofPattern_inj (congrArg (fun x : VPatRule => x.1) h)
  subst hp
  exact ⟨rfl, Prod.ext (PatRHS_mirror p _ _ (congrArg (fun x : VPatRule => x.2) h))
    (PatCheck_mirror p _ _ (congrArg (fun x : VPatRule => x.3) h))⟩

/-- The well-formed rules are exactly lean4lean's. -/
theorem VPatRule_mirror (x : VPatRule) :
    PatRHS.WF x.2 x.1 ∧ PatCheck.WF x.3 x.1 ↔ ∃ p r, x = ofRule p r := by
  constructor
  · obtain ⟨p, rhs, check⟩ := x
    intro h
    have hp := ofPattern_toPattern p
    rw [← hp] at h ⊢
    obtain ⟨r, hr⟩ := (PatRHS.WF_mirror _ _).1 h.1
    obtain ⟨c, hc⟩ := (PatCheck.WF_mirror _ _).1 h.2
    exact ⟨_, ⟨r, c⟩, by rw [ofRule, hr, hc]⟩
  · rintro ⟨p, r, rfl⟩
    exact ⟨(PatRHS.WF_mirror _ _).2 ⟨_, rfl⟩, (PatCheck.WF_mirror _ _).2 ⟨_, rfl⟩⟩

/-! ## Environments (`Theory/VEnv.lean`) -/

noncomputable def ofVConstant (c : Lean4Lean.VConstant) : VConstant := ⟨c.uvars, ofExpr c.type⟩

noncomputable def ofVDefEq (d : Lean4Lean.VDefEq) : VDefEq := ⟨d.uvars, ofExpr d.lhs, ofExpr d.rhs, ofExpr d.type⟩

theorem toVConstant_ofVConstant (c : Lean4Lean.VConstant) : toVConstant (ofVConstant c) = c :=
  congrArg (Lean4Lean.VConstant.mk c.uvars) (toExpr_ofExpr c.type)

theorem toVDefEq_ofVDefEq (d : Lean4Lean.VDefEq) : toVDefEq (ofVDefEq d) = d := by
  show Lean4Lean.VDefEq.mk d.uvars (toExpr (ofExpr d.lhs)) (toExpr (ofExpr d.rhs)) (toExpr (ofExpr d.type)) = d
  rw [toExpr_ofExpr, toExpr_ofExpr, toExpr_ofExpr]

/-- The tl image of a lean4lean environment. -/
noncomputable def ofVEnv (E : Lean4Lean.VEnv) : VEnv :=
  ⟨fun n => ofOption ((E.constants (toName n)).map ofVConstant), fun d => E.defeqs (toVDefEq d),
    fun x => ∃ p r, E.pats p r ∧ x = ofRule p r, fun p => E.projections (toName p.1) (toProjectionInfo p.2)⟩

/-- `env` holds only what `E` holds: its constants, equations, rules and structures. -/
structure Covers (env : VEnv) (E : Lean4Lean.VEnv) : Prop where
  constants : ∀ n ci, env.1 n = .some _ ci → E.constants (toName n) = some (toVConstant ci)
  defeqs : ∀ d, env.2 d → E.defeqs (toVDefEq d)
  pats : ∀ x, env.3 x → ∃ p r, E.pats p r ∧ x = ofRule p r
  projections : ∀ p, env.4 p → E.projections (toName p.1) (toProjectionInfo p.2)

theorem toOption_constants_ofVEnv (E : Lean4Lean.VEnv) (n : VName) :
    (toOption ((ofVEnv E).1 n)).map toVConstant = E.constants (toName n) := by
  show (toOption (ofOption ((E.constants (toName n)).map ofVConstant))).map toVConstant = _
  cases E.constants (toName n) with
  | none => rfl
  | some c => exact congrArg some (toVConstant_ofVConstant c)

theorem pats_ofVEnv (E : Lean4Lean.VEnv) (p : Lean4Lean.Pattern) (r : p.RHS × p.Check) :
    (ofVEnv E).3 (ofRule p r) ↔ E.pats p r := by
  refine ⟨fun ⟨q, s, hs, h⟩ => ?_, fun h => ⟨p, r, h, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := ofRule_inj h
  exact hs

theorem VEnv_mirror (E : Lean4Lean.VEnv) :
    (∀ n, (toOption ((ofVEnv E).1 n)).map toVConstant = E.constants (toName n)) ∧
    (∀ d, (ofVEnv E).2 d ↔ E.defeqs (toVDefEq d)) ∧ (∀ p r, (ofVEnv E).3 (ofRule p r) ↔ E.pats p r) ∧
    (∀ x, (ofVEnv E).3 x → ∃ p r, x = ofRule p r) ∧
    ∀ p, (ofVEnv E).4 p ↔ E.projections (toName p.1) (toProjectionInfo p.2) :=
  ⟨toOption_constants_ofVEnv E, fun _ => Iff.rfl, pats_ofVEnv E, fun _ ⟨p, r, _, h⟩ => ⟨p, r, h⟩,
    fun _ => Iff.rfl⟩

theorem ofVEnv_covers (E : Lean4Lean.VEnv) : Covers (ofVEnv E) E := by
  refine ⟨fun n ci h => ?_, fun _ h => h, fun _ h => h, fun _ h => h⟩
  have := toOption_constants_ofVEnv E n
  rw [h] at this
  exact this.symm

/-! ## The typing judgment (`Theory/Typing/Basic.lean`) -/

theorem length_sound {α β : Type} {f : α → β} {l : List α} {n : Nat} (h : _list_len α l = n) :
    (l.map f).length = n := by
  rw [_list_len_mirror] at h
  rw [List.length_map, h]

/-- Each rule of tl's `IsDefEq` is a rule of lean4lean's, over any environment covering `env`. -/
theorem isDefEq_of_covers {env : VEnv} {E : Lean4Lean.VEnv} (C : Covers env E) {U : Nat} {ctx : List VExpr}
    {e1 e2 ty : VExpr} (h : IsDefEq env U ctx e1 e2 ty) :
    E.IsDefEq U (ctx.map toExpr) (toExpr e1) (toExpr e2) (toExpr ty) := by
  induction h with
  | bvar _ _ _ hl => exact .bvar ((Lookup_mirror _ _ _).1 hl)
  | symm _ _ _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF _ _ _ h1 h2 h3 =>
    exact .sortDF ((VLevel.WF_mirror _ _).1 h1) ((VLevel.WF_mirror _ _).1 h2) ((VLevel.Equiv_mirror _ _).1 h3)
  | constDF _ c ci ls1 ls2 hget h1 h2 hlen heq =>
    show E.IsDefEq U _ (.const (toName c) (ls1.map toLevel)) (.const (toName c) (ls2.map toLevel))
      (toExpr (VExpr.instL ci.2 ls1))
    rw [VExpr.instL_mirror]
    exact .constDF (C.constants _ _ hget) ((levels_wf_mirror _ _).1 h1) ((levels_wf_mirror _ _).1 h2)
      (length_sound hlen) ((levels_equiv_mirror _ _).1 heq)
  | appDF _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    rw [VExpr.inst_mirror]
    exact .appDF ih1 ih2
  | projDF _ tn info levels params indexArgs index sm m1 m2 ft fl hp h1 h2 h3 h4 hft _ _ _ hc hz ih1 ih2 ih3 =>
    have hft' : (toOption (VProjectionInfo.fieldType info tn levels params index sm)).map toExpr = some (toExpr ft) := by
      rw [hft]
      rfl
    rw [VProjectionInfo.fieldType_mirror] at hft'
    simp only [VExpr.mkApps_mirror, List.append_eq, List.map_append, toExpr] at ih2 ih3
    refine .projDF (info := toProjectionInfo info) (fieldLevel := toLevel fl) (indexArgs := indexArgs.map toExpr)
      (C.projections _ hp) ((levels_wf_mirror _ _).1 h1) (length_sound h2) (length_sound h3) (length_sound h4)
      hft' ih1 ih2 ih3 ((VExpr.ClosedN_mirror _ _).1 hc) ?_
    rcases hz with hz | hz
    · refine .inl ?_
      have := (VLevel.IsNeverZero_mirror _).1 hz
      rwa [VLevel.inst_mirror] at this
    · exact .inr ((VLevel.Equiv_mirror _ _).1 hz)
  | lamDF _ _ _ _ _ _ _ _ _ ih1 ih2 => exact .lamDF ih1 ih2
  | forallEDF _ _ _ _ _ _ _ _ _ ih1 ih2 => exact .forallEDF ih1 ih2
  | defeqDF _ _ _ _ _ _ _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ _ _ _ _ _ ih1 ih2 =>
    rw [VExpr.inst_mirror, VExpr.inst_mirror]
    exact .beta ih1 ih2
  | eta _ e dom _ _ ih =>
    show E.IsDefEq U _ (.lam (toExpr dom) (.app (toExpr (VExpr.lift e)) (.bvar 0))) (toExpr e) _
    rw [VExpr.lift_mirror]
    exact .eta ih
  | proofIrrel _ _ _ _ _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra _ df _ hdf h1 hlen =>
    rw [VExpr.instL_mirror, VExpr.instL_mirror, VExpr.instL_mirror]
    exact .extra (df := toVDefEq df) (C.defeqs _ hdf) ((levels_wf_mirror _ _).1 h1) (length_sound hlen)
  | pat _ q rhs check m1 m2 chk e a hp hm _ _ hre _ ih1 ih2 ih3 =>
    obtain ⟨p, r, hr, h⟩ := C.pats _ hp
    injection h with h1 h2 h3
    subst h1 h2 h3
    obtain ⟨g, hg, rfl⟩ := (Matches_mirror p _ _ _).1 hm
    rw [PatRHS.apply_mirror] at ih2 ⊢
    refine .pat hr hg ih1 ih2 ((PatCheck.Realizes_mirror _ _ _ _ _).1 hre) fun t ht => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
    simp only [_list_len_mirror, _list_getD_mirror] at ih3
    exact (forall_getD (fun c : VPatCheck => E.IsDefEq U (_ : List Lean4Lean.VExpr)
      (toExpr c.1) (toExpr c.2) (toExpr c.3)) _ chk).1 ih3 c hc
  | projIota _ tn info index levels args ft field hp _ hlt hf _ ih1 ih2 =>
    simp only [toExpr, VExpr.mkApps_mirror] at ih1 ⊢
    refine .projIota (info := toProjectionInfo info) (C.projections _ hp) ih1 ?_ ih2
    have hlt' : info.2 + index < args.length := by
      rw [_list_len_mirror] at hlt
      exact hlt
    have hf' : args[info.2 + index] = field := by
      simp only [_list_getD_mirror, Nat.add_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt',
        Option.getD_some] at hf
      exact hf
    show (args.map toExpr)[info.2 + index]? = some (toExpr field)
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt', Option.map_some, hf']
  | structEta _ tn info levels params e hp hlen hidx _ _ ih1 ih2 =>
    simp only [toExpr, VExpr.mkApps_mirror, List.append_eq, List.map_append, proj_fields_toExpr, VProjectionInfo.numFields_mirror] at ih1 ih2 ⊢
    exact .structEta (info := toProjectionInfo info) (C.projections _ hp) (length_sound hlen) hidx ih1 ih2

theorem ofExpr_instL (e : Lean4Lean.VExpr) (ls : List Lean4Lean.VLevel) :
    ofExpr (e.instL ls) = VExpr.instL (ofExpr e) (ls.map ofLevel) :=
  toExpr_inj (by rw [toExpr_ofExpr, VExpr.instL_mirror, toExpr_ofExpr, map_toLevel_ofLevel])

theorem ofExpr_inst (e a : Lean4Lean.VExpr) : ofExpr (e.inst a) = VExpr.inst (ofExpr e) (ofExpr a) :=
  toExpr_inj (by rw [toExpr_ofExpr, VExpr.inst_mirror, toExpr_ofExpr, toExpr_ofExpr])

theorem ofExpr_mkApps (f : Lean4Lean.VExpr) (args : List Lean4Lean.VExpr) :
    ofExpr (Lean4Lean.VExpr.mkApps f args) = VExpr.mkApps (ofExpr f) (args.map ofExpr) :=
  toExpr_inj (by rw [toExpr_ofExpr, VExpr.mkApps_mirror, toExpr_ofExpr, map_toExpr_ofExpr])

theorem ofExpr_etaExpansion (info : Lean4Lean.VProjectionInfo) (s : Lean.Name) (levels : List Lean4Lean.VLevel)
    (params : List Lean4Lean.VExpr) (e : Lean4Lean.VExpr) :
    ofExpr (Lean4Lean.VExpr.mkApps (.const info.ctorName levels)
        (params ++ (List.range info.numFields).map fun i => .proj s i e)) =
      VExpr.mkApps (.«r#const» (ofName info.ctorName) (levels.map ofLevel))
        (params.map ofExpr ++ proj_fields (ofName s) (ofExpr e) (VProjectionInfo.numFields (ofProjectionInfo info))) := by
  refine toExpr_inj ?_
  rw [toExpr_ofExpr, VExpr.mkApps_mirror, List.map_append, proj_fields_toExpr, VProjectionInfo.numFields_mirror,
    toProjectionInfo_ofProjectionInfo, toExpr_ofExpr, toName_ofName, map_toExpr_ofExpr]
  show _ = Lean4Lean.VExpr.mkApps (.const (toName (ofName info.ctorName)) ((levels.map ofLevel).map toLevel)) _
  rw [toName_ofName, map_toLevel_ofLevel]

/-- Each rule of lean4lean's `IsDefEq` is a rule of tl's over the image of the environment. -/
theorem isDefEq_of_lean4lean {E : Lean4Lean.VEnv} {U : Nat} {Γ : List Lean4Lean.VExpr} {e1 e2 A : Lean4Lean.VExpr}
    (h : E.IsDefEq U Γ e1 e2 A) : IsDefEq (ofVEnv E) U (Γ.map ofExpr) (ofExpr e1) (ofExpr e2) (ofExpr A) := by
  have wf : ∀ l : Lean4Lean.VLevel, l.WF U → VLevel.WF (ofLevel l) U := fun l h =>
    (VLevel.WF_mirror _ _).2 (by rwa [VLevel_mirror.2])
  have wfs : ∀ ls : List Lean4Lean.VLevel, (∀ l ∈ ls, l.WF U) → levels_wf (ls.map ofLevel) U := fun ls h =>
    (levels_wf_mirror _ _).2 (by rwa [map_toLevel_ofLevel])
  have len : ∀ {α β : Type} (f : α → β) (l : List α) (n : Nat), l.length = n → _list_len β (l.map f) = n :=
    fun f l n h => by rw [_list_len_mirror, List.length_map, h]
  have proj : ∀ s info, E.projections s info → (ofVEnv E).4 ⟨ofName s, ofProjectionInfo info⟩ := fun s info h => by
    show E.projections (toName (ofName s)) (toProjectionInfo (ofProjectionInfo info))
    rwa [toName_ofName, toProjectionInfo_ofProjectionInfo]
  induction h with
  | bvar hl => exact .bvar _ _ _ _ _ (lookup_of_lean4lean hl)
  | symm _ ih => exact .symm _ _ _ _ _ _ ih
  | trans _ _ ih1 ih2 => exact .trans _ _ _ _ _ _ _ ih1 ih2
  | @sortDF l l' _ h1 h2 h3 =>
    exact .sortDF _ _ _ _ _ (wf _ h1) (wf _ h2) ((VLevel.Equiv_mirror _ _).2 (by rwa [VLevel_mirror.2, VLevel_mirror.2]))
  | @constDF c ci ls ls' _ hc h1 h2 hlen heq =>
    rw [ofExpr_instL]
    refine .constDF _ _ _ (ofName c) (ofVConstant ci) (ls.map ofLevel) (ls'.map ofLevel) ?_ (wfs _ h1) (wfs _ h2)
      (len _ _ _ hlen) ((levels_equiv_mirror _ _).2 (by rwa [map_toLevel_ofLevel, map_toLevel_ofLevel]))
    show ofOption ((E.constants (toName (ofName c))).map ofVConstant) = _
    rw [toName_ofName, hc]
    rfl
  | appDF _ _ ih1 ih2 =>
    rw [ofExpr_inst]
    exact .appDF _ _ _ _ _ _ _ _ _ ih1 ih2
  | @projDF typeName info levels params index sourceMajor fieldType _ fieldLevel major indexArgs major' hp h1 h2 h3 h4 hft _ _ _ hc hz ih1 ih2 ih3 =>
    rw [ofExpr_mkApps, List.map_append] at ih2 ih3
    refine .projDF _ _ _ (ofName typeName) (ofProjectionInfo info) (levels.map ofLevel) (params.map ofExpr)
      (indexArgs.map ofExpr) index (ofExpr sourceMajor) (ofExpr major) (ofExpr major') (ofExpr fieldType)
      (ofLevel fieldLevel) (proj _ _ hp) (wfs _ h1) (len _ _ _ h2) (len _ _ _ h3) (len _ _ _ h4) ?_ ih1 ih2 ih3 ?_ ?_
    · refine eq_ofExpr_of_toOption ?_
      rw [VProjectionInfo.fieldType_mirror, toProjectionInfo_ofProjectionInfo, toName_ofName, map_toLevel_ofLevel,
        map_toExpr_ofExpr, toExpr_ofExpr]
      exact hft
    · show VExpr.ClosedN (ofExpr info.ctorType) 0
      rw [VExpr.ClosedN_mirror, toExpr_ofExpr]
      exact hc
    · rcases hz with hz | hz
      · refine .inl ((VLevel.IsNeverZero_mirror _).2 ?_)
        show (toLevel (VLevel.inst (ofLevel info.resultLevel) (levels.map ofLevel))).IsNeverZero
        rwa [VLevel.inst_mirror, VLevel_mirror.2, map_toLevel_ofLevel]
      · exact .inr ((VLevel.Equiv_mirror _ _).2 (by rw [VLevel_mirror.2]; exact hz))
  | lamDF _ _ ih1 ih2 => exact .lamDF _ _ _ _ _ _ _ _ _ ih1 ih2
  | forallEDF _ _ ih1 ih2 => exact .forallEDF _ _ _ _ _ _ _ _ _ ih1 ih2
  | defeqDF _ _ ih1 ih2 => exact .defeqDF _ _ _ _ _ _ _ _ ih1 ih2
  | beta _ _ ih1 ih2 =>
    rw [ofExpr_inst, ofExpr_inst]
    exact .beta _ _ _ _ _ _ _ ih1 ih2
  | @eta _ e A B _ ih =>
    show IsDefEq (ofVEnv E) U _ (.lam (ofExpr A) (.app (ofExpr e.lift) (.bvar 0))) (ofExpr e) _
    rw [ofExpr_lift]
    exact .eta _ _ _ _ _ _ ih
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel _ _ _ _ _ _ ih1 ih2 ih3
  | @extra df ls _ hdf h1 hlen =>
    rw [ofExpr_instL, ofExpr_instL, ofExpr_instL]
    refine .extra _ _ _ (ofVDefEq df) (ls.map ofLevel) ?_ (wfs _ h1) (len _ _ _ hlen)
    show E.defeqs (toVDefEq (ofVDefEq df))
    rwa [toVDefEq_ofVDefEq]
  | @pat e _ A p r m1 m2 chk hr hm _ _ hre _ ih1 ih2 ih3 =>
    have happ : ofExpr (r.1.apply m1 m2) = PatRHS.apply (ofRHS p r.1) (m1.map ofLevel) (holes p m2) :=
      toExpr_inj (by rw [toExpr_ofExpr, PatRHS.apply_mirror, map_toLevel_ofLevel])
    rw [happ] at ih2 ⊢
    refine .pat _ _ _ (ofPattern p) (ofRHS p r.1) (ofCheck p r.2) (m1.map ofLevel) (holes p m2) (chk.map ofTriple)
      (ofExpr e) (ofExpr A) ⟨p, r, hr, rfl⟩ (matches_of_lean4lean hm) ih1 ih2 ?_ fun i hi => ?_
    · refine (PatCheck.Realizes_mirror _ _ _ _ _).2 ?_
      rwa [map_toLevel_ofLevel, map_toTriple_ofTriple]
    · simp only [_list_len_mirror] at hi
      simp only [_list_getD_mirror]
      refine (forall_getD (fun c : VPatCheck => IsDefEq (ofVEnv E) U (_ : List VExpr) c.1 c.2 c.3) _
        (chk.map ofTriple)).2 (fun c hc => ?_) i hi
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
      exact ih3 t ht
  | @projIota typeName info _ index levels args fieldType field hp _ hget _ ih1 ih2 =>
    show IsDefEq (ofVEnv E) U _ (.proj (ofName typeName) index (ofExpr (Lean4Lean.VExpr.mkApps (.const info.ctorName levels) args)))
      (ofExpr field) (ofExpr fieldType)
    have hih : IsDefEq (ofVEnv E) U _ (.proj (ofName typeName) index (ofExpr (Lean4Lean.VExpr.mkApps (.const info.ctorName levels) args)))
      (.proj (ofName typeName) index (ofExpr (Lean4Lean.VExpr.mkApps (.const info.ctorName levels) args))) (ofExpr fieldType) := ih1
    rw [ofExpr_mkApps] at hih ⊢
    obtain ⟨hlt, hat⟩ := List.getElem?_eq_some_iff.1 hget
    refine .projIota _ _ _ (ofName typeName) (ofProjectionInfo info) index (levels.map ofLevel) (args.map ofExpr)
      (ofExpr fieldType) (ofExpr field) (proj _ _ hp) hih ?_ ?_ ih2
    · show info.nparams + index < _list_len VExpr (args.map ofExpr)
      rw [_list_len_mirror, List.length_map]
      exact hlt
    · show _list_getD VExpr (args.map ofExpr) (info.nparams + index) _ = ofExpr field
      have hlt' : info.nparams + index < (args.map ofExpr).length := by rwa [List.length_map]
      rw [_list_getD_mirror, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
        List.getElem_map, hat]
  | @structEta typeName info _ e levels params hp hlen hidx _ _ ih1 ih2 =>
    rw [ofExpr_etaExpansion] at ih2 ⊢
    rw [ofExpr_mkApps] at ih1 ih2 ⊢
    exact .structEta _ _ _ (ofName typeName) (ofProjectionInfo info) (levels.map ofLevel) (params.map ofExpr) (ofExpr e)
      (proj _ _ hp) (len _ _ _ hlen) hidx ih1 ih2

theorem IsDefEq_mirror (E : Lean4Lean.VEnv) (U : Nat) (ctx : List VExpr) (e1 e2 ty : VExpr) :
    IsDefEq (ofVEnv E) U ctx e1 e2 ty ↔ E.IsDefEq U (ctx.map toExpr) (toExpr e1) (toExpr e2) (toExpr ty) := by
  refine ⟨isDefEq_of_covers (ofVEnv_covers E), fun h => ?_⟩
  have := isDefEq_of_lean4lean h
  rwa [map_ofExpr_toExpr, ofExpr_toExpr, ofExpr_toExpr, ofExpr_toExpr] at this

theorem HasType_mirror (E : Lean4Lean.VEnv) (U : Nat) (ctx : List VExpr) (e ty : VExpr) :
    HasType (ofVEnv E) U ctx e ty ↔ E.HasType U (ctx.map toExpr) (toExpr e) (toExpr ty) :=
  IsDefEq_mirror E U ctx e e ty

theorem IsType_mirror (E : Lean4Lean.VEnv) (U : Nat) (ctx : List VExpr) (ty : VExpr) :
    IsType (ofVEnv E) U ctx ty ↔ E.IsType U (ctx.map toExpr) (toExpr ty) := by
  constructor
  · rintro ⟨u, h⟩
    exact ⟨toLevel u, (HasType_mirror E U ctx ty (.sort u)).1 h⟩
  · rintro ⟨u, h⟩
    refine ⟨ofLevel u, (HasType_mirror E U ctx ty (.sort (ofLevel u))).2 ?_⟩
    show E.HasType U (ctx.map toExpr) (toExpr ty) (.sort (toLevel (ofLevel u)))
    rwa [VLevel_mirror.2]

/-! ### `VEnv`'s operations and the quotient (`Theory/VEnv.lean`, `Theory/Quot.lean`), over images -/

theorem ofOption_toOption {α : Type} (o : TactileUnit_tl_toml.Option α) : ofOption (toOption o) = o := by
  cases o <;> rfl

theorem toOption_ofOption {α : Type} (o : _root_.Option α) : toOption (ofOption o) = o := by
  cases o <;> rfl

theorem Option_mirror : (∀ (α : Type) (o : TactileUnit_tl_toml.Option α), ofOption (toOption o) = o) ∧
    ∀ (α : Type) (o : _root_.Option α), toOption (ofOption o) = o :=
  ⟨fun _ => ofOption_toOption, fun _ => toOption_ofOption⟩

theorem vname_beq_iff (a b : VName) : VName.beq a b = true ↔ toName a = toName b := by
  induction a generalizing b with
  | anonymous =>
    cases b with
    | anonymous => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | str _ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Lean.Name.noConfusion h⟩
    | num _ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Lean.Name.noConfusion h⟩
  | str p s ih =>
    cases b with
    | str q t =>
      show (VName.beq p q && @decide (s = t) (_string_dec_eq s t)) = true ↔
        Lean.Name.str (toName p) s = Lean.Name.str (toName q) t
      rw [Bool.and_eq_true, @decide_eq_true_iff _ (_string_dec_eq s t), ih, Lean.Name.str.injEq]
    | anonymous => exact ⟨fun h => Bool.noConfusion h, fun h => Lean.Name.noConfusion h⟩
    | num _ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Lean.Name.noConfusion h⟩
  | num p i ih =>
    cases b with
    | num q j =>
      show (VName.beq p q && @decide (i = j) (Nat.decEq i j)) = true ↔
        Lean.Name.num (toName p) i = Lean.Name.num (toName q) j
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, Lean.Name.num.injEq]
    | anonymous => exact ⟨fun h => Bool.noConfusion h, fun h => Lean.Name.noConfusion h⟩
    | str _ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Lean.Name.noConfusion h⟩

theorem toName_inj {a b : VName} (h : toName a = toName b) : a = b := by
  rw [← ofName_toName a, h, ofName_toName]

/-! ### Levels of `Lean.Level` (`VLevel.ofLevel`, `VLevel.prependShift`) -/

noncomputable def toLeanLevel : LeanLevel → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLeanLevel l)
  | .max a b => .max (toLeanLevel a) (toLeanLevel b)
  | .imax a b => .imax (toLeanLevel a) (toLeanLevel b)
  | .param n => .param (toName n)
  | .mvar n => .mvar ⟨toName n⟩

theorem LeanLevel_mirror (l : Lean.Level) : ∃ t : LeanLevel, toLeanLevel t = l := by
  induction l with
  | zero => exact ⟨.zero, rfl⟩
  | succ _ ih => obtain ⟨t, rfl⟩ := ih; exact ⟨.succ t, rfl⟩
  | max _ _ iha ihb => obtain ⟨a, rfl⟩ := iha; obtain ⟨b, rfl⟩ := ihb; exact ⟨.max a b, rfl⟩
  | imax _ _ iha ihb => obtain ⟨a, rfl⟩ := iha; obtain ⟨b, rfl⟩ := ihb; exact ⟨.imax a b, rfl⟩
  | param n => exact ⟨.param (ofName n), congrArg Lean.Level.param (toName_ofName n)⟩
  | mvar m =>
    obtain ⟨n⟩ := m
    exact ⟨.mvar (ofName n), congrArg (fun x => Lean.Level.mvar ⟨x⟩) (toName_ofName n)⟩

theorem name_idx_mirror (ls : List VName) (n : VName) : name_idx ls n = (ls.map toName).idxOf (toName n) := by
  induction ls with
  | nil => rfl
  | cons x t ih =>
    show (if VName.beq x n = true then 0 else (name_idx t n).add 1) = (toName x :: t.map toName).idxOf (toName n)
    rw [List.idxOf_cons, ih]
    by_cases h : VName.beq x n = true
    · rw [ite_eq_left h, show (toName x == toName n) = true from beq_iff_eq.2 ((vname_beq_iff x n).1 h)]
      rfl
    · rw [ite_eq_right h, show (toName x == toName n) = false from beq_eq_false_iff_ne.2 (mt (vname_beq_iff x n).2 h)]
      rfl

theorem VLevel.ofLevel_mirror (ls : List VName) (l : LeanLevel) :
    (toOption (VLevel.ofLevel ls l)).map toLevel = Lean4Lean.VLevel.ofLevel (ls.map toName) (toLeanLevel l) := by
  induction l with
  | zero => rfl
  | succ a ih =>
    show _ = (Lean4Lean.VLevel.ofLevel (ls.map toName) (toLeanLevel a)).bind fun x => some (Lean4Lean.VLevel.succ x)
    rw [← ih]
    show (toOption (TactileUnit_tl_toml.Option.rec (.none VLevel) (fun x => .some VLevel x.succ)
      (VLevel.ofLevel ls a))).map toLevel = _
    cases VLevel.ofLevel ls a <;> rfl
  | max a b iha ihb =>
    show _ = (Lean4Lean.VLevel.ofLevel (ls.map toName) (toLeanLevel a)).bind fun x =>
      (Lean4Lean.VLevel.ofLevel (ls.map toName) (toLeanLevel b)).bind fun y => some (Lean4Lean.VLevel.max x y)
    rw [← iha, ← ihb]
    show (toOption (TactileUnit_tl_toml.Option.rec (.none VLevel)
      (fun x => TactileUnit_tl_toml.Option.rec (.none VLevel) (fun y => .some VLevel (x.max y)) (VLevel.ofLevel ls b))
      (VLevel.ofLevel ls a))).map toLevel = _
    cases VLevel.ofLevel ls a <;> cases VLevel.ofLevel ls b <;> rfl
  | imax a b iha ihb =>
    show _ = (Lean4Lean.VLevel.ofLevel (ls.map toName) (toLeanLevel a)).bind fun x =>
      (Lean4Lean.VLevel.ofLevel (ls.map toName) (toLeanLevel b)).bind fun y => some (Lean4Lean.VLevel.imax x y)
    rw [← iha, ← ihb]
    show (toOption (TactileUnit_tl_toml.Option.rec (.none VLevel)
      (fun x => TactileUnit_tl_toml.Option.rec (.none VLevel) (fun y => .some VLevel (x.imax y)) (VLevel.ofLevel ls b))
      (VLevel.ofLevel ls a))).map toLevel = _
    cases VLevel.ofLevel ls a <;> cases VLevel.ofLevel ls b <;> rfl
  | param n =>
    show (toOption (if name_idx ls n < _list_len VName ls then .some VLevel (.param (name_idx ls n))
        else .none VLevel)).map toLevel =
      if (ls.map toName).idxOf (toName n) < (ls.map toName).length then some (.param ((ls.map toName).idxOf (toName n)))
      else none
    rw [name_idx_mirror, _list_len_mirror, List.length_map]
    split <;> rfl
  | mvar _ => rfl

theorem VLevel.prependShift_mirror (n : Nat) : (VLevel.prependShift n).map toLevel = Lean4Lean.VLevel.prependShift n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (_list_snoc VLevel (VLevel.prependShift n) (.param (n + 1))).map toLevel =
      (List.range (n + 1)).map fun i => .param (i + 1)
    rw [_list_snoc_mirror, List.map_append, ih, List.range_succ, List.map_append]
    rfl

theorem toVDefEq_inj {a b : VDefEq} (h : toVDefEq a = toVDefEq b) : a = b := by
  have rt : ∀ d : VDefEq, ofVDefEq (toVDefEq d) = d := fun d => by
    show VDefEq.mk d.1 (ofExpr (toExpr d.2)) (ofExpr (toExpr d.3)) (ofExpr (toExpr d.4)) = d
    rw [ofExpr_toExpr, ofExpr_toExpr, ofExpr_toExpr]
  rw [← rt a, h, rt]

theorem VEnv.empty_mirror : VEnv.empty = ofVEnv Lean4Lean.VEnv.empty := by
  show VEnv.mk (fun _ => .none _) (fun _ => False) (fun _ => False) (fun _ => False) =
    VEnv.mk (fun _ => .none _) (fun _ => False) (ofVEnv Lean4Lean.VEnv.empty).3 (fun _ => False)
  have : (fun _ : VPatRule => False) = (ofVEnv Lean4Lean.VEnv.empty).3 :=
    funext fun _ => propext ⟨False.elim, fun ⟨_, _, h, _⟩ => h⟩
  rw [this]

theorem VEnv.contains_mirror (E : Lean4Lean.VEnv) (n : VName) :
    VEnv.contains (ofVEnv E) n ↔ E.contains (toName n) := by
  show ¬(ofOption ((E.constants (toName n)).map ofVConstant) = .none _) ↔ ∃ ci, E.constants (toName n) = some ci
  cases h : E.constants (toName n) with
  | none => exact ⟨fun h => (h rfl).elim, fun ⟨_, h⟩ => nomatch h⟩
  | some c =>
    refine ⟨fun _ => ⟨c, rfl⟩, fun _ h => ?_⟩
    have := congrArg toOption h
    rw [toOption_ofOption] at this
    exact nomatch this

theorem VEnv.add_const_mirror (E : Lean4Lean.VEnv) (n : VName) (c : VConstant) :
    VEnv.add_const (ofVEnv E) n c = ofOption ((E.addConst (toName n) (toVConstant c)).map ofVEnv) := by
  have rt : ofVConstant (toVConstant c) = c := congrArg (VConstant.mk c.1) (ofExpr_toExpr c.2)
  have hn : (ofVEnv E).1 n = ofOption ((E.constants (toName n)).map ofVConstant) := rfl
  unfold VEnv.add_const Lean4Lean.VEnv.addConst
  rw [hn]
  cases h : E.constants (toName n) with
  | some _ => rfl
  | none =>
    refine congrArg (TactileUnit_tl_toml.Option.some VEnv) ?_
    show VEnv.mk _ (ofVEnv E).2 (ofVEnv E).3 (ofVEnv E).4 = VEnv.mk _ (ofVEnv E).2 (ofVEnv E).3 (ofVEnv E).4
    congr 1
    funext x
    show Bool.rec ((ofVEnv E).1 x) (.some _ c) (VName.beq x n) =
      ofOption ((if toName n = toName x then some (toVConstant c) else E.constants (toName x)).map ofVConstant)
    cases hb : VName.beq x n with
    | true =>
      rw [ite_eq_left ((vname_beq_iff x n).1 hb).symm]
      show _ = TactileUnit_tl_toml.Option.some VConstant (ofVConstant (toVConstant c))
      rw [rt]
    | false =>
      have hne : ¬toName n = toName x := fun e => by
        have := (vname_beq_iff x n).2 e.symm
        rw [hb] at this
        exact Bool.noConfusion this
      rw [ite_eq_right hne]
      rfl

theorem VEnv.add_defeq_mirror (E : Lean4Lean.VEnv) (df : VDefEq) :
    VEnv.add_defeq (ofVEnv E) df = ofVEnv (E.addDefEq (toVDefEq df)) := by
  have : (fun x : VDefEq => x = df ∨ E.defeqs (toVDefEq x)) =
      (fun x => toVDefEq x = toVDefEq df ∨ E.defeqs (toVDefEq x)) :=
    funext fun x => propext (or_congr_left ⟨congrArg toVDefEq, toVDefEq_inj⟩)
  show VEnv.mk (ofVEnv E).1 (fun x => x = df ∨ E.defeqs (toVDefEq x)) (ofVEnv E).3 (ofVEnv E).4 =
    VEnv.mk (ofVEnv E).1 (fun x => toVDefEq x = toVDefEq df ∨ E.defeqs (toVDefEq x)) (ofVEnv E).3 (ofVEnv E).4
  rw [this]

theorem ofVConstant_toVConstant (c : VConstant) : ofVConstant (toVConstant c) = c := by
  show (⟨c.1, ofExpr (toExpr c.2)⟩ : VConstant) = ⟨c.1, c.2⟩
  rw [ofExpr_toExpr]

theorem VEnv.add_pat_mirror (E : Lean4Lean.VEnv) (p : Lean4Lean.Pattern) (r : p.RHS × p.Check) :
    VEnv.add_pat (ofVEnv E) (ofPattern p) (ofRHS p r.1) (ofCheck p r.2) = ofVEnv (E.addPat p r) := by
  have : (fun x : VPatRule => x = ofRule p r ∨ (ofVEnv E).3 x) = (ofVEnv (E.addPat p r)).3 := by
    funext x
    refine propext ⟨?_, ?_⟩
    · rintro (rfl | ⟨q, s, hs, rfl⟩)
      · exact ⟨p, r, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨q, s, .inr hs, rfl⟩
    · rintro ⟨q, s, ⟨e, he⟩ | hs, rfl⟩
      · subst e
        exact .inl (congrArg (ofRule q) he)
      · exact .inr ⟨q, s, hs, rfl⟩
  show VEnv.mk (ofVEnv E).1 (ofVEnv E).2 (fun x => x = ofRule p r ∨ (ofVEnv E).3 x) (ofVEnv E).4 =
    VEnv.mk (ofVEnv E).1 (ofVEnv E).2 (ofVEnv (E.addPat p r)).3 (ofVEnv E).4
  rw [this]

theorem VEnv.le_mirror (E1 E2 : Lean4Lean.VEnv) : VEnv.le (ofVEnv E1) (ofVEnv E2) ↔ E1 ≤ E2 := by
  have get : ∀ (E : Lean4Lean.VEnv) n ci, (ofVEnv E).1 n = .some _ ci ↔ E.constants (toName n) = some (toVConstant ci) := by
    intro E n ci
    constructor
    · intro h
      have := congrArg (fun o => (toOption o).map toVConstant) h
      rwa [toOption_constants_ofVEnv] at this
    · intro h
      show ofOption ((E.constants (toName n)).map ofVConstant) = .some _ ci
      rw [h]
      show ofOption (some (ofVConstant (toVConstant ci))) = .some _ ci
      rw [ofVConstant_toVConstant]
      rfl
  constructor
  · rintro ⟨⟨⟨hc, hd⟩, hp⟩, hj⟩
    refine ⟨fun {n a} h => ?_, fun {df} h => ?_, fun {p r} h => ?_, fun {n i} h => ?_⟩
    · have h1 : (ofVEnv E1).1 (ofName n) = .some _ (ofVConstant a) :=
        (get E1 _ _).2 (by rwa [toName_ofName, toVConstant_ofVConstant])
      have := (get E2 _ _).1 (hc _ _ h1)
      rwa [toName_ofName, toVConstant_ofVConstant] at this
    · have := hd (ofVDefEq df) (show E1.defeqs (toVDefEq (ofVDefEq df)) by rwa [toVDefEq_ofVDefEq])
      change E2.defeqs (toVDefEq (ofVDefEq df)) at this
      rwa [toVDefEq_ofVDefEq] at this
    · exact (pats_ofVEnv E2 p r).1 (hp _ ((pats_ofVEnv E1 p r).2 h))
    · have h1 : (ofVEnv E1).4 ⟨ofName n, ofProjectionInfo i⟩ := by
        show E1.projections (toName (ofName n)) (toProjectionInfo (ofProjectionInfo i))
        rwa [toName_ofName, toProjectionInfo_ofProjectionInfo]
      have := hj ⟨ofName n, ofProjectionInfo i⟩ h1
      change E2.projections (toName (ofName n)) (toProjectionInfo (ofProjectionInfo i)) at this
      rwa [toName_ofName, toProjectionInfo_ofProjectionInfo] at this
  · intro h
    refine ⟨⟨⟨fun n ci hn => (get E2 _ _).2 (h.constants ((get E1 _ _).1 hn)), fun _ hd => h.defeqs hd⟩,
      fun x ⟨p, r, hr, hx⟩ => ⟨p, r, h.pats hr, hx⟩⟩, fun _ hp => h.projections hp⟩

noncomputable def toProjectionEntry (e : VProjectionEntry) : Lean4Lean.VProjectionEntry :=
  ⟨toName e.1, toProjectionInfo e.2⟩

theorem ofProjectionInfo_toProjectionInfo (i : VProjectionInfo) : ofProjectionInfo (toProjectionInfo i) = i := by
  cases i
  simp only [toProjectionInfo, ofProjectionInfo, VLevel_mirror.1, ofName_toName, ofExpr_toExpr]

theorem VEnv.add_projection_mirror (E : Lean4Lean.VEnv) (e : VProjectionEntry) :
    VEnv.add_projection (ofVEnv E) e = ofVEnv (E.addProjection (toProjectionEntry e)) := by
  have inj : ∀ x : VProjectionEntry, toName x.1 = toName e.1 → toProjectionInfo x.2 = toProjectionInfo e.2 → x = e := by
    intro x h1 h2
    have h3 := congrArg ofProjectionInfo h2
    rw [ofProjectionInfo_toProjectionInfo, ofProjectionInfo_toProjectionInfo] at h3
    show (⟨x.1, x.2⟩ : VProjectionEntry) = ⟨e.1, e.2⟩
    rw [toName_inj h1, h3]
  have : (fun x : VProjectionEntry => x = e ∨ E.projections (toName x.1) (toProjectionInfo x.2)) =
      (fun x => (toName x.1 = toName e.1 ∧ toProjectionInfo x.2 = toProjectionInfo e.2) ∨
        E.projections (toName x.1) (toProjectionInfo x.2)) :=
    funext fun x => propext (or_congr_left ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => inj x h.1 h.2⟩)
  show VEnv.mk (ofVEnv E).1 (ofVEnv E).2 (ofVEnv E).3
      (fun x => x = e ∨ E.projections (toName x.1) (toProjectionInfo x.2)) =
    VEnv.mk (ofVEnv E).1 (ofVEnv E).2 (ofVEnv E).3
      (fun x => (toName x.1 = toName e.1 ∧ toProjectionInfo x.2 = toProjectionInfo e.2) ∨
        E.projections (toName x.1) (toProjectionInfo x.2))
  rw [this]

theorem VEnv.add_projections_mirror (E : Lean4Lean.VEnv) (es : List VProjectionEntry) :
    VEnv.add_projections (ofVEnv E) es = ofVEnv (E.addProjections (es.map toProjectionEntry)) := by
  unfold VEnv.add_projections
  rw [_list_foldl_mirror]
  induction es generalizing E with
  | nil => rfl
  | cons e es ih =>
    show es.foldl _ (VEnv.add_projection (ofVEnv E) e) = _
    rw [VEnv.add_projection_mirror]
    exact ih _

theorem quot_const_mirror : toVConstant quot_const = Lean4Lean.quotConst := rfl
theorem quot_mk_const_mirror : toVConstant quot_mk_const = Lean4Lean.quotMkConst := rfl
theorem quot_lift_const_mirror : toVConstant quot_lift_const = Lean4Lean.quotLiftConst := rfl
theorem quot_ind_const_mirror : toVConstant quot_ind_const = Lean4Lean.quotIndConst := rfl
theorem quot_lift_defeq_mirror : toVDefEq quot_lift_defeq = Lean4Lean.quotDefEq := rfl

theorem quot_ready_mirror (E : Lean4Lean.VEnv) : quot_ready (ofVEnv E) ↔ E.QuotReady := by
  show ofOption ((E.constants (toName eq_name)).map ofVConstant) =
      .some _ (ofVConstant Lean4Lean.eqConst) ↔ E.constants `Eq = some Lean4Lean.eqConst
  rw [eq_name_mirror]
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have := congrArg toOption h
  rw [toOption_ofOption] at this
  change _ = some (ofVConstant Lean4Lean.eqConst) at this
  cases hc : E.constants `Eq with
  | none => rw [hc] at this; exact nomatch this
  | some c =>
    rw [hc] at this
    have := Option.some.inj this
    rw [← toVConstant_ofVConstant c, this, toVConstant_ofVConstant]

theorem add_quot_mirror (E : Lean4Lean.VEnv) : add_quot (ofVEnv E) = ofOption (E.addQuot.map ofVEnv) := by
  unfold add_quot Lean4Lean.VEnv.addQuot
  rw [VEnv.add_const_mirror, quot_name_mirror, quot_const_mirror]
  cases E.addConst `Quot Lean4Lean.quotConst with
  | none => rfl
  | some E1 =>
    simp only [Option.map_some, ofOption, Option.bind_eq_bind, Option.bind_some]
    rw [VEnv.add_const_mirror, quot_mk_name_mirror, quot_mk_const_mirror]
    cases E1.addConst `Quot.mk Lean4Lean.quotMkConst with
    | none => rfl
    | some E2 =>
      simp only [Option.map_some, ofOption, Option.bind_some]
      rw [VEnv.add_const_mirror, quot_lift_name_mirror, quot_lift_const_mirror]
      cases E2.addConst `Quot.lift Lean4Lean.quotLiftConst with
      | none => rfl
      | some E3 =>
        simp only [Option.map_some, ofOption, Option.bind_some]
        rw [VEnv.add_const_mirror, quot_ind_name_mirror, quot_ind_const_mirror]
        cases E3.addConst `Quot.ind Lean4Lean.quotIndConst with
        | none => rfl
        | some E4 =>
          simp only [Option.map_some, ofOption, Option.bind_some]
          rw [VEnv.add_defeq_mirror, quot_lift_defeq_mirror]

/-! ### Contexts and well-formedness -/

theorem IsDefEqU_mirror (E : Lean4Lean.VEnv) (U : Nat) (ctx : List VExpr) (e1 e2 : VExpr) :
    IsDefEqU (ofVEnv E) U ctx e1 e2 ↔ E.IsDefEqU U (ctx.map toExpr) (toExpr e1) (toExpr e2) := by
  constructor
  · rintro ⟨ty, h⟩
    exact ⟨toExpr ty, (IsDefEq_mirror E U ctx e1 e2 ty).1 h⟩
  · rintro ⟨A, h⟩
    refine ⟨ofExpr A, (IsDefEq_mirror E U ctx e1 e2 (ofExpr A)).2 ?_⟩
    rwa [toExpr_ofExpr]

theorem isDefEqCtx_of_lean4lean {E : Lean4Lean.VEnv} {U : Nat} {Γ0 Γ1 Γ2 : List Lean4Lean.VExpr}
    (h : E.IsDefEqCtx U Γ0 Γ1 Γ2) :
    IsDefEqCtx (ofVEnv E) U (Γ0.map ofExpr) (Γ1.map ofExpr) (Γ2.map ofExpr) := by
  induction h with
  | zero => exact .zero _ _ _
  | @succ _ _ _ _ u _ hd ih => exact .succ _ _ _ _ _ _ _ (ofLevel u) ih (by
      have := isDefEq_of_lean4lean hd
      rwa [show ofExpr (.sort u) = .sort (ofLevel u) from rfl] at this)

theorem IsDefEqCtx_mirror (E : Lean4Lean.VEnv) (U : Nat) (ctx0 ctx1 ctx2 : List VExpr) :
    IsDefEqCtx (ofVEnv E) U ctx0 ctx1 ctx2 ↔
      E.IsDefEqCtx U (ctx0.map toExpr) (ctx1.map toExpr) (ctx2.map toExpr) := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ _ _ _ _ _ hd ih => exact .succ ih ((IsDefEq_mirror _ _ _ _ _ _).1 hd)
  · intro h
    have := isDefEqCtx_of_lean4lean h
    simp only [map_ofExpr_toExpr] at this
    exact this

theorem VExpr.WF_mirror (E : Lean4Lean.VEnv) (U : Nat) (ctx : List VExpr) (e : VExpr) :
    VExpr.WF e (ofVEnv E) U ctx ↔ Lean4Lean.VExpr.WF E U (ctx.map toExpr) (toExpr e) :=
  IsDefEqU_mirror E U ctx e e

theorem VConstant.WF_mirror (E : Lean4Lean.VEnv) (c : VConstant) :
    VConstant.WF c (ofVEnv E) ↔ Lean4Lean.VConstant.WF E (toVConstant c) :=
  IsType_mirror E _ [] _

theorem VDefEq.WF_mirror (E : Lean4Lean.VEnv) (df : VDefEq) :
    VDefEq.WF df (ofVEnv E) ↔ Lean4Lean.VDefEq.WF E (toVDefEq df) :=
  and_congr (HasType_mirror E _ [] _ _) (HasType_mirror E _ [] _ _)

theorem VDefVal.WF_mirror (E : Lean4Lean.VEnv) (dv : VDefVal) :
    VDefVal.WF dv (ofVEnv E) ↔ Lean4Lean.VDefVal.WF E (toVDefVal dv) :=
  HasType_mirror E _ [] _ _

theorem OnCtx_mirror (ctx : List VExpr) (P : List VExpr → VExpr → Prop) :
    OnCtx ctx P ↔ Lean4Lean.OnCtx (ctx.map toExpr) (fun Γ A => P (Γ.map ofExpr) (ofExpr A)) := by
  induction ctx with
  | nil => exact Iff.rfl
  | cons a t ih =>
    show OnCtx t P ∧ P t a ↔
      Lean4Lean.OnCtx (t.map toExpr) (fun Γ A => P (Γ.map ofExpr) (ofExpr A)) ∧
        P ((t.map toExpr).map ofExpr) (ofExpr (toExpr a))
    rw [map_ofExpr_toExpr, ofExpr_toExpr]
    exact and_congr_left' ih

/-! ### Well-formed reduction rules (`Theory/Typing/Basic.lean`) -/

theorem PatTyped_mirror (E : Lean4Lean.VEnv) (p : Lean4Lean.Pattern) (r : p.RHS × p.Check) :
    PatTyped (ofVEnv E) (ofPattern p) (ofRHS p r.1) (ofCheck p r.2) ↔ E.PatTyped p r := by
  have params : ∀ U, (Lean4Lean.VLevel.params U).map ofLevel = VLevel.params U := fun U => by
    rw [← VLevel.params_mirror, map_ofLevel_toLevel]
  constructor
  · rintro ⟨U, ctx, e, m2, ty, ⟨⟨hm, hg⟩, he⟩, hr⟩
    obtain ⟨g, hm', rfl⟩ := (Matches_mirror _ _ _ _).1 hm
    rw [VLevel.params_mirror] at hm'
    refine ⟨U, ctx.map toExpr, toExpr e, g, toExpr ty, hm', ?_, (HasType_mirror _ _ _ _ _).1 he, ?_⟩
    · rw [List.length_map, ← _list_len_mirror]
      exact (PatRHS.Generic_mirror _ _ _ _).1 hg
    · have := (HasType_mirror _ _ _ _ _).1 hr
      rwa [PatRHS.apply_mirror, VLevel.params_mirror] at this
  · rintro ⟨U, Γ, e, g, B, hm, hg, he, hr⟩
    refine ⟨U, Γ.map ofExpr, ofExpr e, holes p g, ofExpr B, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := matches_of_lean4lean hm
      rwa [params] at this
    · refine (PatRHS.Generic_mirror _ _ _ _).2 ?_
      rw [_list_len_mirror, List.length_map]
      exact hg
    · refine (HasType_mirror _ _ _ _ _).2 ?_
      rw [map_toExpr_ofExpr, toExpr_ofExpr, toExpr_ofExpr]
      exact he
    · refine (HasType_mirror _ _ _ _ _).2 ?_
      rw [map_toExpr_ofExpr, PatRHS.apply_mirror, VLevel.params_mirror, toExpr_ofExpr]
      exact hr

theorem PatWF_mirror (E : Lean4Lean.VEnv) (p : Lean4Lean.Pattern) (r : p.RHS × p.Check) :
    PatWF (ofVEnv E) (ofPattern p) (ofRHS p r.1) (ofCheck p r.2) ↔ E.PatWF p r :=
  and_congr (PatTyped_mirror E p r) (TemplateHeaded_mirror p r.1)

/-! ### Declarations (`Theory/VDecl.lean`, `Theory/Typing/Env.lean`)

`VDeclWF` is `VDecl.WF` but for inductive declarations, whose premise `VInductDecl.WF` tl does not
specify: it is `False`, so tl accepts none, and `VDeclWF`, `VEnvWFDecls` and `VEnv.WF` stay pending.
Every other rule is proved equivalent to lean4lean's, both ways; `induct`'s and the histories are
below, after `addInduct` ("Well-formed histories"). -/

theorem of_ofOption_some {o : _root_.Option Lean4Lean.VEnv} {e : VEnv} (h : ofOption (o.map ofVEnv) = .some _ e) :
    ∃ E, o = some E ∧ e = ofVEnv E := by
  have := congrArg toOption h
  rw [toOption_ofOption] at this
  obtain ⟨E, h1, h2⟩ := Option.map_eq_some_iff.1 this
  exact ⟨E, h1, h2.symm⟩

theorem add_const_some {E E1 : Lean4Lean.VEnv} {n : VName} {c : VConstant}
    (h : E.addConst (toName n) (toVConstant c) = some E1) : VEnv.add_const (ofVEnv E) n c = .some _ (ofVEnv E1) := by
  rw [VEnv.add_const_mirror, h]
  rfl

theorem add_const_vals_mirror (E : Lean4Lean.VEnv) (cvs : List VConstVal) :
    add_const_vals (ofVEnv E) cvs = ofOption ((E.addConstVals (cvs.map toVConstVal)).map ofVEnv) := by
  have fold : ∀ (cvs : List VConstVal) (o : _root_.Option Lean4Lean.VEnv), cvs.foldl (fun acc cv =>
        TactileUnit_tl_toml.Option.rec (TactileUnit_tl_toml.Option.none VEnv) (fun x => VEnv.add_const x cv.2 cv.1) acc)
        (ofOption (o.map ofVEnv)) = ofOption ((o.bind fun E => E.addConstVals (cvs.map toVConstVal)).map ofVEnv) := by
    intro cvs
    induction cvs with
    | nil => intro o; cases o <;> rfl
    | cons cv cvs ih =>
      intro o
      cases o with
      | none => exact ih none
      | some E =>
        show cvs.foldl _ (VEnv.add_const (ofVEnv E) cv.2 cv.1) = _
        rw [VEnv.add_const_mirror, ih]
        rfl
  unfold add_const_vals
  rw [_list_foldl_mirror]
  exact fold cvs (some E)

theorem VEnv.add_consts_mirror (E : Lean4Lean.VEnv) (cis : List VDefVal) :
    VEnv.add_consts (ofVEnv E) cis = ofOption ((E.addConsts (cis.map toVDefVal)).map ofVEnv) := by
  have fold : ∀ (cis : List VDefVal) (o : _root_.Option Lean4Lean.VEnv), cis.foldl (fun acc ci =>
        TactileUnit_tl_toml.Option.rec (TactileUnit_tl_toml.Option.none VEnv)
          (fun x => VEnv.add_const x ci.1.2 ci.1.1) acc)
        (ofOption (o.map ofVEnv)) = ofOption ((o.bind fun E => E.addConsts (cis.map toVDefVal)).map ofVEnv) := by
    intro cis
    induction cis with
    | nil => intro o; cases o <;> rfl
    | cons ci cis ih =>
      intro o
      cases o with
      | none => exact ih none
      | some E =>
        show cis.foldl _ (VEnv.add_const (ofVEnv E) ci.1.2 ci.1.1) = _
        rw [VEnv.add_const_mirror, ih]
        rfl
  unfold VEnv.add_consts
  rw [_list_foldl_mirror]
  exact fold cis (some E)

theorem VEnv.add_defeqs_mirror (E : Lean4Lean.VEnv) (cis : List VDefVal) :
    VEnv.add_defeqs (ofVEnv E) cis = ofVEnv (E.addDefEqs (cis.map toVDefVal)) := by
  unfold VEnv.add_defeqs
  rw [_list_foldl_mirror]
  induction cis generalizing E with
  | nil => rfl
  | cons ci cis ih =>
    show cis.foldl _ (VEnv.add_defeq (ofVEnv E) (VDefVal.toDefEq ci)) = _
    rw [VEnv.add_defeq_mirror, VDefVal.toDefEq_mirror]
    exact ih _

/-- A premise over the indices of a list, as tl states `∀ ci ∈ cis`. -/
theorem forall_index {α : Type} (P : α → Prop) (d : α) (l : List α) :
    (∀ i, i < _list_len α l → P (_list_getD α l i d)) ↔ ∀ x ∈ l, P x := by
  rw [_list_len_mirror, _list_getD_mirror]
  exact forall_getD P d l

theorem VDeclWF_axiom_rule (E : Lean4Lean.VEnv) (ci : VConstVal) (env2 : VEnv) :
    VDeclWF (ofVEnv E) (.«axiom» ci) env2 ↔
      ∃ E2, Lean4Lean.VDecl.WF E (.«axiom» (toVConstVal ci)) E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i ht hadd
    rw [VEnv.add_const_mirror] at hadd
    obtain ⟨E1, h1, rfl⟩ := of_ofOption_some hadd
    exact ⟨E1, .«axiom» ((VConstant.WF_mirror _ _).1 ht) h1, rfl⟩
  · rintro ⟨E2, hwf, rfl⟩
    cases hwf
    rename_i ht hadd
    exact .«axiom» _ _ _ ((VConstant.WF_mirror _ _).2 ht) (add_const_some hadd)

theorem VDeclWF_def_rule (E : Lean4Lean.VEnv) (dv : VDefVal) (env2 : VEnv) :
    VDeclWF (ofVEnv E) (.«def» dv) env2 ↔
      ∃ E2, Lean4Lean.VDecl.WF E (.«def» (toVDefVal dv)) E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i e1 ht hadd
    rw [VEnv.add_const_mirror] at hadd
    obtain ⟨E1, h1, rfl⟩ := of_ofOption_some hadd
    refine ⟨_, .«def» ((HasType_mirror _ _ _ _ _).1 ht) h1, ?_⟩
    rw [VEnv.add_defeq_mirror, VDefVal.toDefEq_mirror]
  · rintro ⟨E2, hwf, rfl⟩
    cases hwf
    rename_i E1 ht hadd
    rw [← VDefVal.toDefEq_mirror, ← VEnv.add_defeq_mirror]
    exact .«def» _ _ _ ((HasType_mirror _ _ _ _ _).2 ht) (add_const_some hadd)

theorem VDeclWF_mutualDef_rule (E : Lean4Lean.VEnv) (cis : List VDefVal) (env2 : VEnv) :
    VDeclWF (ofVEnv E) (.mutualDef cis) env2 ↔
      ∃ E2, Lean4Lean.VDecl.WF E (.mutualDef (cis.map toVDefVal)) E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i e1 h1 hadd h3
    rw [VEnv.add_consts_mirror] at hadd
    obtain ⟨E1, h2, rfl⟩ := of_ofOption_some hadd
    refine ⟨_, .mutualDef (List.forall_mem_map.2 fun ci hci => ?_) h2 (List.forall_mem_map.2 fun ci hci => ?_), ?_⟩
    · exact (VConstant.WF_mirror _ _).1
        ((forall_index (fun ci : VDefVal => VConstant.WF ci.1.1 (ofVEnv E)) _ _).1 h1 ci hci)
    · exact (VDefVal.WF_mirror _ _).1
        ((forall_index (fun ci : VDefVal => VDefVal.WF ci (ofVEnv E1)) _ _).1 h3 ci hci)
    · rw [VEnv.add_defeqs_mirror]
  · rintro ⟨E2, hwf, rfl⟩
    cases hwf with
    | mutualDef h1 hadd h3 =>
      rename_i E1
      rw [← VEnv.add_defeqs_mirror]
      refine .mutualDef _ _ _
        ((forall_index (fun ci : VDefVal => VConstant.WF ci.1.1 (ofVEnv E)) _ _).2 fun ci hci =>
          (VConstant.WF_mirror _ _).2 (h1 _ (List.mem_map_of_mem hci)))
        (by rw [VEnv.add_consts_mirror, hadd]; rfl)
        ((forall_index (fun ci : VDefVal => VDefVal.WF ci (ofVEnv E1)) _ _).2 fun ci hci =>
          (VDefVal.WF_mirror _ _).2 (h3 _ (List.mem_map_of_mem hci)))

theorem VDeclWF_opaque_rule (E : Lean4Lean.VEnv) (dv : VDefVal) (env2 : VEnv) :
    VDeclWF (ofVEnv E) (.«opaque» dv) env2 ↔
      ∃ E2, Lean4Lean.VDecl.WF E (.«opaque» (toVDefVal dv)) E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i ht hadd
    rw [VEnv.add_const_mirror] at hadd
    obtain ⟨E1, h1, rfl⟩ := of_ofOption_some hadd
    exact ⟨E1, .«opaque» ((VDefVal.WF_mirror _ _).1 ht) h1, rfl⟩
  · rintro ⟨E2, hwf, rfl⟩
    cases hwf
    rename_i ht hadd
    exact .«opaque» _ _ _ ((VDefVal.WF_mirror _ _).2 ht) (add_const_some hadd)

theorem VDeclWF_example_rule (E : Lean4Lean.VEnv) (dv : VDefVal) (env2 : VEnv) :
    VDeclWF (ofVEnv E) (.«example» dv) env2 ↔
      ∃ E2, Lean4Lean.VDecl.WF E (.«example» (toVDefVal dv)) E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i ht
    exact ⟨E, .«example» ((VDefVal.WF_mirror _ _).1 ht), rfl⟩
  · rintro ⟨E2, hwf, rfl⟩
    cases hwf
    rename_i ht
    exact .«example» _ _ ((VDefVal.WF_mirror _ _).2 ht)

theorem VDeclWF_quot_rule (E : Lean4Lean.VEnv) (env2 : VEnv) :
    VDeclWF (ofVEnv E) .quot env2 ↔ ∃ E2, Lean4Lean.VDecl.WF E .quot E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i hr hadd
    rw [add_quot_mirror] at hadd
    obtain ⟨E2, h1, rfl⟩ := of_ofOption_some hadd
    exact ⟨E2, .quot ((quot_ready_mirror _).1 hr) h1, rfl⟩
  · rintro ⟨E2, hwf, rfl⟩
    cases hwf
    rename_i hr hadd
    exact .quot _ _ ((quot_ready_mirror _).2 hr) (by rw [add_quot_mirror, hadd]; rfl)

/-! ## Inductive declarations (`Theory/VDecl.lean`, `Theory/Inductive/AddInduct.lean`) -/

theorem VExpr.closedN_dec_mirror (e : VExpr) (k : Nat) :
    VExpr.closedN_dec e k = true ↔ (toExpr e).ClosedN k := by
  induction e generalizing k with
  | bvar i => exact iff_of_eq Nat.ble_eq
  | sort _ => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | «r#const» _ _ => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | app f a ihf iha => exact Bool.and_eq_true_iff.trans (and_congr (ihf k) (iha k))
  | proj _ _ _ ih => exact ih k
  | lam _ _ iht ihb => exact Bool.and_eq_true_iff.trans (and_congr (iht k) (ihb (k + 1)))
  | forallE _ _ iht ihb => exact Bool.and_eq_true_iff.trans (and_congr (iht k) (ihb (k + 1)))

/-! ### ι patterns (`Theory/Typing/Pattern.lean`) -/

noncomputable def toSimplePattern : SimplePattern → Lean4Lean.SimplePattern
  | .iota r m c n => .iota (toName r) m (toName c) n
  | .defn c => .defn (toName c)

theorem SimplePattern_mirror (s : Lean4Lean.SimplePattern) : ∃ t : SimplePattern, toSimplePattern t = s := by
  cases s with
  | iota r m c n => exact ⟨.iota (ofName r) m (ofName c) n, by simp only [toSimplePattern, toName_ofName]⟩
  | defn c => exact ⟨.defn (ofName c), by simp only [toSimplePattern, toName_ofName]⟩

theorem Pattern.varN_mirror (p : Pattern) (n : Nat) : toPattern (Pattern.varN p n) = (toPattern p).varN n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Lean4Lean.Pattern.var ih

theorem SimplePattern.toPattern_mirror (s : SimplePattern) :
    toPattern (SimplePattern.toPattern s) = (toSimplePattern s).toPattern := by
  cases s with
  | iota r m c n =>
    show Lean4Lean.Pattern.app (toPattern (Pattern.varN (.«r#const» r) m)) (toPattern (Pattern.varN (.«r#const» c) n)) = _
    rw [Pattern.varN_mirror, Pattern.varN_mirror]
    rfl
  | defn c => rfl

theorem varN_pathOf_mirror (q : Lean4Lean.Pattern) : ∀ (k i : Nat) (h : i < k),
    varN_pathOf k i = ofPath (q.varN k) (Lean4Lean.Pattern.varN_pathOf k i h)
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, i, h => by
    show (if i = k then PatPath.none else PatPath.some (varN_pathOf k i)) = _
    by_cases hik : i = k
    · have e : Lean4Lean.Pattern.varN_pathOf (q := q) (k + 1) i h = (none : _root_.Option (q.varN k).Path) := dite_eq_left hik
      rw [ite_eq_left hik]
      exact (congrArg (ofPath (q.varN (k + 1))) e).symm
    · have e : Lean4Lean.Pattern.varN_pathOf (q := q) (k + 1) i h =
          (some (Lean4Lean.Pattern.varN_pathOf (q := q) k i (by omega)) : _root_.Option (q.varN k).Path) := dite_eq_right hik
      rw [ite_eq_right hik]
      exact (congrArg PatPath.some (varN_pathOf_mirror q k i (by omega))).trans
        (congrArg (ofPath (q.varN (k + 1))) e).symm

theorem iota_rec_paths_mirror (m n : Nat) :
    iota_rec_paths m n = (List.range n).map fun i => PatPath.inl (varN_pathOf m i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show _list_snoc PatPath (iota_rec_paths m n) (PatPath.inl (varN_pathOf m n)) = _
    rw [_list_snoc_mirror, ih, List.range_succ, List.map_append]
    rfl

theorem iota_ctor_paths_mirror (m cnp n : Nat) :
    iota_ctor_paths m cnp n = (List.range n).map fun j => PatPath.inr (varN_pathOf m (cnp + j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show _list_snoc PatPath (iota_ctor_paths m cnp n) (PatPath.inr (varN_pathOf m (cnp + n))) = _
    rw [_list_snoc_mirror, ih, List.range_succ, List.map_append]
    rfl

/-- `pmap` of a function that ignores the membership proof is `map`. -/
theorem pmap_ignore {α β : Type} {P : α → Prop} (f : (a : α) → P a → β) (g : α → β) (h : ∀ a p, f a p = g a) :
    ∀ (l : List α) (H : ∀ a ∈ l, P a), l.pmap f H = l.map g
  | [], _ => rfl
  | a :: t, H => by
    rw [List.pmap_cons, List.map_cons, h, pmap_ignore f g h t]

theorem iotaPaths_mirror (r c : Lean.Name) (k nind cnp nf : Nat) :
    iotaPaths k nind cnp nf = (Lean4Lean.SimplePattern.iotaPaths r c k nind cnp nf).map
      (ofPath (Lean4Lean.SimplePattern.iota r (k + nind) c (cnp + nf)).toPattern) := by
  let pf := (Lean4Lean.Pattern.const r).varN (k + nind)
  let pa := (Lean4Lean.Pattern.const c).varN (cnp + nf)
  let f : pf.Path ⊕ pa.Path → PatPath := ofPath (.app pf pa)
  let l1 : List (pf.Path ⊕ pa.Path) := (List.range k).pmap
    (fun i (hi : i < k + nind) => Sum.inl (Lean4Lean.Pattern.varN_pathOf (q := .const r) (k + nind) i hi))
    (fun _ hi => by have := List.mem_range.1 hi; omega)
  let l2 : List (pf.Path ⊕ pa.Path) := (List.range nf).pmap
    (fun j (hj : cnp + j < cnp + nf) => Sum.inr (Lean4Lean.Pattern.varN_pathOf (q := .const c) (cnp + nf) (cnp + j) hj))
    (fun _ hj => by have := List.mem_range.1 hj; omega)
  have h1 : l1.map f = iota_rec_paths (k + nind) k := by
    rw [iota_rec_paths_mirror]
    show List.map f (List.pmap _ _ _) = _
    rw [List.map_pmap]
    exact pmap_ignore _ _ (fun i h => congrArg PatPath.inl (varN_pathOf_mirror (.const r) _ i h).symm) _ _
  have h2 : l2.map f = iota_ctor_paths (cnp + nf) cnp nf := by
    rw [iota_ctor_paths_mirror]
    show List.map f (List.pmap _ _ _) = _
    rw [List.map_pmap]
    exact pmap_ignore _ _ (fun j h => congrArg PatPath.inr (varN_pathOf_mirror (.const c) _ (cnp + j) h).symm) _ _
  show iota_rec_paths (k + nind) k ++ iota_ctor_paths (cnp + nf) cnp nf = List.map f (l1 ++ l2)
  rw [List.map_append, h1, h2]

theorem iota_fold_mirror (base : PatRHS) (paths : List PatPath) :
    iota_fold base paths = (paths.map PatRHS.var).foldl PatRHS.app base := by
  induction paths generalizing base with
  | nil => rfl
  | cons x t ih => exact ih (PatRHS.app base (PatRHS.var x))

theorem ofRHS_foldl_var (p : Lean4Lean.Pattern) (f : p.RHS) (l : List p.Path) :
    ofRHS p ((l.map Lean4Lean.Pattern.RHS.var).foldl Lean4Lean.Pattern.RHS.app f) =
      iota_fold (ofRHS p f) (l.map (ofPath p)) := by
  induction l generalizing f with
  | nil => rfl
  | cons x t ih => exact ih (f.app (.var x))

theorem iotaRHS_prime_mirror (r c : Lean.Name) (k nind cnp nf : Nat) (rhs : Lean4Lean.VExpr) (h : rhs.Closed) :
    iotaRHS_prime k nind cnp nf (ofExpr rhs) =
      ofRHS (Lean4Lean.SimplePattern.iota r (k + nind) c (cnp + nf)).toPattern
        (Lean4Lean.SimplePattern.iotaRHS' r c k nind cnp nf rhs h) := by
  unfold Lean4Lean.SimplePattern.iotaRHS'
  rw [ofRHS_foldl_var, ← iotaPaths_mirror r c]
  rfl

theorem iotaRHS_mirror (r c : Lean.Name) (np nm nmin nind cnp nf : Nat) (rhs : Lean4Lean.VExpr) (h : rhs.Closed) :
    iotaRHS np nm nmin nind cnp nf (ofExpr rhs) =
      ofRHS (Lean4Lean.SimplePattern.iota r (np + nm + nmin + nind) c (cnp + nf)).toPattern
        (Lean4Lean.SimplePattern.iotaRHS r c np nm nmin nind cnp nf rhs h) :=
  iotaRHS_prime_mirror r c (np + nm + nmin) nind cnp nf rhs h

/-! ### The records -/

noncomputable def toVRecRule (r : VRecRule) : Lean4Lean.VRecRule := ⟨toName r.1, r.2, r.3, toExpr r.4⟩

noncomputable def toVInductiveType (t : VInductiveType) : Lean4Lean.VInductiveType :=
  ⟨toVConstVal t.1, t.2, toLevel t.3, t.4.map toVConstVal⟩

noncomputable def toVRecursor (r : VRecursor) : Lean4Lean.VRecursor :=
  ⟨toVConstVal r.1, r.2.map toName, r.3, r.4, r.5, r.6, r.7, r.8.map toVRecRule⟩

noncomputable def toVInductDecl (d : VInductDecl) : Lean4Lean.VInductDecl :=
  ⟨d.1, d.2, d.3.map toVInductiveType, d.4, d.5.map toVRecursor⟩

noncomputable def toVInductBlock (b : VInductBlock) : Lean4Lean.VInductBlock :=
  ⟨b.1.map toVConstVal, b.2.map toVConstVal, b.3.map toVConstVal, b.4.map toVDefEq, b.5.map toProjectionEntry⟩

theorem map_surj {α β : Type} {f : α → β} (h : ∀ b, ∃ a, f a = b) : ∀ l : List β, ∃ l' : List α, l'.map f = l
  | [] => ⟨[], rfl⟩
  | b :: t => by
    obtain ⟨a, rfl⟩ := h b
    obtain ⟨l, rfl⟩ := map_surj h t
    exact ⟨a :: l, rfl⟩

theorem VRecRule_mirror (r : Lean4Lean.VRecRule) : ∃ t : VRecRule, toVRecRule t = r := by
  refine ⟨⟨ofName r.ctor, r.ctorParams, r.nfields, ofExpr r.rhs⟩, ?_⟩
  show Lean4Lean.VRecRule.mk (toName (ofName r.ctor)) r.ctorParams r.nfields (toExpr (ofExpr r.rhs)) = r
  rw [toName_ofName, toExpr_ofExpr]

theorem VInductiveType_mirror (t : Lean4Lean.VInductiveType) : ∃ s : VInductiveType, toVInductiveType s = t := by
  obtain ⟨c, hc⟩ := VConstVal_mirror t.toVConstVal
  obtain ⟨cs, hcs⟩ := map_surj VConstVal_mirror t.ctors
  refine ⟨⟨c, t.numIndices, ofLevel t.resultLevel, cs⟩, ?_⟩
  show Lean4Lean.VInductiveType.mk (toVConstVal c) t.numIndices (toLevel (ofLevel t.resultLevel)) (cs.map toVConstVal) = t
  rw [hc, VLevel_mirror.2, hcs]

theorem VRecursor_mirror (r : Lean4Lean.VRecursor) : ∃ t : VRecursor, toVRecursor t = r := by
  obtain ⟨c, hc⟩ := VConstVal_mirror r.toVConstVal
  obtain ⟨all, hall⟩ := map_surj (f := toName) (fun n => ⟨ofName n, toName_ofName n⟩) r.all
  obtain ⟨rules, hrules⟩ := map_surj VRecRule_mirror r.rules
  refine ⟨⟨c, all, r.numParams, r.numMotives, r.numMinors, r.numIndices, r.k, rules⟩, ?_⟩
  show Lean4Lean.VRecursor.mk (toVConstVal c) (all.map toName) r.numParams r.numMotives r.numMinors r.numIndices r.k
    (rules.map toVRecRule) = r
  rw [hc, hall, hrules]

theorem VInductDecl_mirror (d : Lean4Lean.VInductDecl) : ∃ t : VInductDecl, toVInductDecl t = d := by
  obtain ⟨types, htypes⟩ := map_surj VInductiveType_mirror d.types
  obtain ⟨recs, hrecs⟩ := map_surj VRecursor_mirror d.recs
  refine ⟨⟨d.uvars, d.nparams, types, d.isUnsafe, recs⟩, ?_⟩
  show Lean4Lean.VInductDecl.mk d.uvars d.nparams (types.map toVInductiveType) d.isUnsafe (recs.map toVRecursor) = d
  rw [htypes, hrecs]

theorem VInductBlock_mirror (b : Lean4Lean.VInductBlock) : ∃ t : VInductBlock, toVInductBlock t = b := by
  obtain ⟨types, h1⟩ := map_surj VConstVal_mirror b.types
  obtain ⟨ctors, h2⟩ := map_surj VConstVal_mirror b.ctors
  obtain ⟨recs, h3⟩ := map_surj VConstVal_mirror b.recursors
  obtain ⟨rules, h4⟩ := map_surj VDefEq_mirror b.rules
  obtain ⟨projs, h5⟩ := map_surj (f := toProjectionEntry) VProjectionEntry_mirror b.projections
  refine ⟨⟨types, ctors, recs, rules, projs⟩, ?_⟩
  show Lean4Lean.VInductBlock.mk (types.map toVConstVal) (ctors.map toVConstVal) (recs.map toVConstVal)
    (rules.map toVDefEq) (projs.map toProjectionEntry) = b
  rw [h1, h2, h3, h4, h5]

noncomputable def toVDecl : VDecl → Lean4Lean.VDecl
  | .«axiom» ci => .«axiom» (toVConstVal ci)
  | .«def» d => .«def» (toVDefVal d)
  | .«opaque» d => .«opaque» (toVDefVal d)
  | .«example» d => .«example» (toVDefVal d)
  | .quot => .quot
  | .induct d => .induct (toVInductDecl d)
  | .mutualDef ds => .mutualDef (ds.map toVDefVal)

theorem VDecl_mirror (d : Lean4Lean.VDecl) : ∃ t : VDecl, toVDecl t = d := by
  cases d with
  | «axiom» ci => obtain ⟨c, h⟩ := VConstVal_mirror ci; exact ⟨.«axiom» c, congrArg _ h⟩
  | «def» d => obtain ⟨c, h⟩ := VDefVal_mirror d; exact ⟨.«def» c, congrArg _ h⟩
  | «opaque» d => obtain ⟨c, h⟩ := VDefVal_mirror d; exact ⟨.«opaque» c, congrArg _ h⟩
  | «example» d => obtain ⟨c, h⟩ := VDefVal_mirror d; exact ⟨.«example» c, congrArg _ h⟩
  | quot => exact ⟨.quot, rfl⟩
  | induct d => obtain ⟨c, h⟩ := VInductDecl_mirror d; exact ⟨.induct c, congrArg _ h⟩
  | mutualDef ds => obtain ⟨c, h⟩ := map_surj VDefVal_mirror ds; exact ⟨.mutualDef c, congrArg _ h⟩

theorem VRecursor.getMajorIdx_mirror (r : VRecursor) : VRecursor.getMajorIdx r = (toVRecursor r).getMajorIdx := rfl

theorem VRecursor.getFirstIndexIdx_mirror (r : VRecursor) :
    VRecursor.getFirstIndexIdx r = (toVRecursor r).getFirstIndexIdx := rfl

/-! ### The names and projections of a declaration -/

theorem foldl_snoc {α β : Type} (f : α → β) (l : List α) (acc : List β) :
    l.foldl (fun acc a => _list_snoc β acc (f a)) acc = acc ++ l.map f := by
  induction l generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons a t ih =>
    rw [List.foldl_cons, ih, _list_snoc_mirror, List.map_cons, List.append_assoc]
    rfl

theorem foldl_append {α β : Type} (f : α → List β) (l : List α) (acc : List β) :
    l.foldl (fun acc a => acc ++ f a) acc = acc ++ l.flatMap f := by
  induction l generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons a t ih => rw [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

theorem foldl_filterMap_map {α β γ δ : Type} (F : List γ → α → List γ) (g : α → β) (G : β → _root_.Option δ)
    (h : γ → δ) (step : ∀ acc a, (F acc a).map h = acc.map h ++ (G (g a)).toList) (l : List α) (acc : List γ) :
    (l.foldl F acc).map h = acc.map h ++ (l.map g).filterMap G := by
  induction l generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons a t ih =>
    rw [List.foldl_cons, ih, step, List.map_cons, List.filterMap_cons]
    cases G (g a) with
    | none => rw [_root_.Option.toList_none, List.append_nil]
    | some b => rw [_root_.Option.toList_some, List.append_assoc]; rfl

theorem const_names_mirror (cs : List VConstVal) :
    (const_names cs).map toName = (cs.map toVConstVal).map (·.name) := by
  unfold const_names
  rw [_list_foldl_mirror, foldl_snoc (fun c : VConstVal => c.2), List.nil_append, List.map_map, List.map_map]
  rfl

theorem param_vars_mirror (n depth : Nat) :
    (param_vars n depth).map toExpr = (List.range n).reverse.map fun i => Lean4Lean.VExpr.bvar (depth + i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Lean4Lean.VExpr.bvar (depth + n) :: (param_vars n depth).map toExpr = _
    rw [ih, List.range_succ, List.reverse_append]
    rfl

theorem VInductDecl.paramVars_mirror (d : VInductDecl) (depth : Nat) :
    (VInductDecl.paramVars d depth).map toExpr = (toVInductDecl d).paramVars depth :=
  param_vars_mirror d.2 depth

theorem VInductDecl.typeConstants_mirror (d : VInductDecl) :
    (VInductDecl.typeConstants d).map toVConstVal = (toVInductDecl d).typeConstants := by
  unfold VInductDecl.typeConstants
  rw [_list_foldl_mirror, foldl_snoc (fun t : VInductiveType => t.1), List.nil_append, List.map_map]
  show _ = (d.3.map toVInductiveType).map Lean4Lean.VInductiveType.toVConstVal
  rw [List.map_map]
  rfl

theorem VInductDecl.constructorConstants_mirror (d : VInductDecl) :
    (VInductDecl.constructorConstants d).map toVConstVal = (toVInductDecl d).constructorConstants := by
  unfold VInductDecl.constructorConstants
  rw [_list_foldl_mirror]
  show (d.3.foldl (fun acc t => acc ++ t.4) []).map toVConstVal =
    (d.3.map toVInductiveType).flatMap Lean4Lean.VInductiveType.ctors
  rw [foldl_append, List.nil_append, List.map_flatMap, List.flatMap_map]
  rfl

theorem VInductDecl.sourceNames_mirror (d : VInductDecl) :
    (VInductDecl.sourceNames d).map toName = (toVInductDecl d).sourceNames := by
  show (const_names (VInductDecl.typeConstants d) ++ const_names (VInductDecl.constructorConstants d)).map toName = _
  rw [List.map_append, const_names_mirror, const_names_mirror, VInductDecl.typeConstants_mirror,
    VInductDecl.constructorConstants_mirror]
  rfl

theorem VInductDecl.projectionEntries_mirror (d : VInductDecl) :
    (VInductDecl.projectionEntries d).map toProjectionEntry = (toVInductDecl d).projectionEntries := by
  unfold VInductDecl.projectionEntries Lean4Lean.VInductDecl.projectionEntries
  rw [_list_foldl_mirror]
  refine (foldl_filterMap_map _ toVInductiveType _ _ (fun acc t => ?_) d.3 []).trans (List.nil_append _)
  obtain ⟨c, n, l, cs⟩ := t
  match cs with
  | [] => exact (List.append_nil _).symm
  | [k] =>
    show (_list_snoc VProjectionEntry acc _).map toProjectionEntry = _
    rw [_list_snoc_mirror, List.map_append]
    rfl
  | _ :: _ :: _ => exact (List.append_nil _).symm

/-! ### The stages of `addInduct` -/

theorem VEnv.add_defeq_rules_mirror (E : Lean4Lean.VEnv) (dfs : List VDefEq) :
    VEnv.add_defeq_rules (ofVEnv E) dfs = ofVEnv (E.addDefEqRules (dfs.map toVDefEq)) := by
  unfold VEnv.add_defeq_rules
  rw [_list_foldl_mirror]
  induction dfs generalizing E with
  | nil => rfl
  | cons df dfs ih =>
    show dfs.foldl _ (VEnv.add_defeq (ofVEnv E) df) = _
    rw [VEnv.add_defeq_mirror]
    exact ih _

/-- A tl step on an `Option` is a `bind`. -/
theorem rec_ofOption_map (o : _root_.Option Lean4Lean.VEnv) (f : VEnv → TactileUnit_tl_toml.Option VEnv)
    (g : Lean4Lean.VEnv → _root_.Option Lean4Lean.VEnv) (H : ∀ E, f (ofVEnv E) = ofOption ((g E).map ofVEnv)) :
    TactileUnit_tl_toml.Option.rec (motive := fun _ => TactileUnit_tl_toml.Option VEnv)
      (TactileUnit_tl_toml.Option.none VEnv) f (ofOption (o.map ofVEnv)) = ofOption ((o.bind g).map ofVEnv) := by
  cases o with
  | none => rfl
  | some E => exact H E

theorem VInductBlock.install_mirror (E : Lean4Lean.VEnv) (b : VInductBlock) :
    VInductBlock.install b (ofVEnv E) = ofOption (((toVInductBlock b).install E).map ofVEnv) := by
  unfold VInductBlock.install Lean4Lean.VInductBlock.install
  rw [add_const_vals_mirror]
  refine rec_ofOption_map _ _ _ fun E1 => ?_
  rw [add_const_vals_mirror]
  refine rec_ofOption_map _ _ _ fun E2 => ?_
  rw [VEnv.add_projections_mirror, add_const_vals_mirror]
  refine rec_ofOption_map _ _ _ fun E3 => ?_
  rw [VEnv.add_defeq_rules_mirror]
  rfl

theorem VEnv.add_rec_rule_mirror (E : Lean4Lean.VEnv) (r : VRecursor) (ru : VRecRule) :
    VEnv.add_rec_rule (ofVEnv E) r ru = ofOption ((E.addRecRule (toVRecursor r) (toVRecRule ru)).map ofVEnv) := by
  unfold Lean4Lean.VEnv.addRecRule
  show (if VExpr.closedN_dec ru.4 0 = true then _ else _) = _
  by_cases h : (toExpr ru.4).Closed
  · rw [ite_eq_left ((VExpr.closedN_dec_mirror _ _).2 h), dite_eq_left (show (toVRecRule ru).rhs.Closed from h)]
    refine congrArg (TactileUnit_tl_toml.Option.some VEnv) ?_
    show VEnv.add_pat (ofVEnv E) (SimplePattern.toPattern (.iota r.1.2 (VRecursor.getMajorIdx r) ru.1 (ru.2 + ru.3)))
      (iotaRHS r.3 r.4 r.5 r.6 ru.2 ru.3 ru.4) PatCheck.«r#true» = _
    have hp : SimplePattern.toPattern (.iota r.1.2 (VRecursor.getMajorIdx r) ru.1 (ru.2 + ru.3)) =
        ofPattern (Lean4Lean.SimplePattern.iota (toName r.1.2) (VRecursor.getMajorIdx r) (toName ru.1)
          (ru.2 + ru.3)).toPattern := by
      rw [← ofPattern_toPattern (SimplePattern.toPattern _), SimplePattern.toPattern_mirror]
      rfl
    have hr := iotaRHS_mirror (toName r.1.2) (toName ru.1) r.3 r.4 r.5 r.6 ru.2 ru.3 (toExpr ru.4) h
    rw [ofExpr_toExpr] at hr
    rw [hp, hr]
    exact VEnv.add_pat_mirror E _ (_, .true)
  · rw [ite_eq_right (mt (VExpr.closedN_dec_mirror _ _).1 h), dite_eq_right (show ¬(toVRecRule ru).rhs.Closed from h)]
    rfl

theorem add_rules_of_mirror (o : _root_.Option Lean4Lean.VEnv) (r : VRecursor) :
    add_rules_of (ofOption (o.map ofVEnv)) r = ofOption ((o.bind fun E =>
      (toVRecursor r).rules.foldlM (fun e ru => e.addRecRule (toVRecursor r) ru) E).map ofVEnv) := by
  have fold : ∀ (rs : List VRecRule) (o : _root_.Option Lean4Lean.VEnv), rs.foldl (fun acc ru =>
        TactileUnit_tl_toml.Option.rec (TactileUnit_tl_toml.Option.none VEnv) (fun x => VEnv.add_rec_rule x r ru) acc)
        (ofOption (o.map ofVEnv)) = ofOption ((o.bind fun E =>
          (rs.map toVRecRule).foldlM (fun e ru => e.addRecRule (toVRecursor r) ru) E).map ofVEnv) := by
    intro rs
    induction rs with
    | nil => intro o; cases o <;> rfl
    | cons ru rs ih =>
      intro o
      cases o with
      | none => exact ih none
      | some E =>
        show rs.foldl _ (VEnv.add_rec_rule (ofVEnv E) r ru) = _
        rw [VEnv.add_rec_rule_mirror, ih]
        rfl
  unfold add_rules_of
  rw [_list_foldl_mirror]
  exact fold r.8 o

theorem VInductDecl.addTypes_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addTypes d (ofVEnv E) = ofOption (((toVInductDecl d).addTypes E).map ofVEnv) := by
  rw [Lean4Lean.VInductDecl.addTypes_eq_addConstVals, ← VInductDecl.typeConstants_mirror]
  exact add_const_vals_mirror E _

theorem VInductDecl.addCtors_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addCtors d (ofVEnv E) = ofOption (((toVInductDecl d).addCtors E).map ofVEnv) := by
  rw [Lean4Lean.VInductDecl.addCtors_eq_addConstVals, ← VInductDecl.constructorConstants_mirror]
  exact add_const_vals_mirror E _

theorem VInductDecl.addProjs_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addProjs d (ofVEnv E) = ofVEnv ((toVInductDecl d).addProjs E) := by
  unfold VInductDecl.addProjs Lean4Lean.VInductDecl.addProjs
  rw [VEnv.add_projections_mirror, VInductDecl.projectionEntries_mirror]

theorem addRecs_eq_addConstVals (d : Lean4Lean.VInductDecl) (E : Lean4Lean.VEnv) :
    d.addRecs E = E.addConstVals (d.recs.map (·.toVConstVal)) := by
  unfold Lean4Lean.VInductDecl.addRecs
  induction d.recs generalizing E with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldlM_cons, List.map_cons, Lean4Lean.VEnv.addConstVals]
    cases E.addConst r.name r.toVConstVal.toVConstant <;> simp [ih]

theorem VInductDecl.addRecs_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addRecs d (ofVEnv E) = ofOption (((toVInductDecl d).addRecs E).map ofVEnv) := by
  unfold VInductDecl.addRecs
  rw [_list_foldl_mirror, foldl_snoc (fun r : VRecursor => r.1), List.nil_append, add_const_vals_mirror,
    addRecs_eq_addConstVals]
  show ofOption ((E.addConstVals ((d.5.map fun r => r.1).map toVConstVal)).map ofVEnv) =
    ofOption ((E.addConstVals ((d.5.map toVRecursor).map (·.toVConstVal))).map ofVEnv)
  rw [List.map_map, List.map_map]
  rfl

theorem VInductDecl.addRules_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addRules d (ofVEnv E) = ofOption (((toVInductDecl d).addRules E).map ofVEnv) := by
  have fold : ∀ (rs : List VRecursor) (o : _root_.Option Lean4Lean.VEnv),
      rs.foldl (fun acc r => add_rules_of acc r) (ofOption (o.map ofVEnv)) = ofOption ((o.bind fun E =>
        (rs.map toVRecursor).foldlM (fun e r => r.rules.foldlM (fun e ru => e.addRecRule r ru) e) E).map ofVEnv) := by
    intro rs
    induction rs with
    | nil => intro o; cases o <;> rfl
    | cons r rs ih =>
      intro o
      show rs.foldl _ (add_rules_of (ofOption (o.map ofVEnv)) r) = _
      rw [add_rules_of_mirror, ih]
      cases o <;> rfl
  unfold VInductDecl.addRules Lean4Lean.VInductDecl.addRules
  rw [_list_foldl_mirror]
  exact fold d.5 (some E)

theorem VInductDecl.addTypesCtors_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addTypesCtors d (ofVEnv E) = ofOption (((toVInductDecl d).addTypesCtors E).map ofVEnv) := by
  unfold VInductDecl.addTypesCtors Lean4Lean.VInductDecl.addTypesCtors
  rw [VInductDecl.addTypes_mirror]
  cases (toVInductDecl d).addTypes E with
  | none => rfl
  | some E1 => exact VInductDecl.addCtors_mirror d E1

theorem VInductDecl.addTypesCtorsProjs_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addTypesCtorsProjs d (ofVEnv E) = ofOption (((toVInductDecl d).addTypesCtorsProjs E).map ofVEnv) := by
  unfold VInductDecl.addTypesCtorsProjs Lean4Lean.VInductDecl.addTypesCtorsProjs
  rw [VInductDecl.addTypesCtors_mirror]
  cases (toVInductDecl d).addTypesCtors E with
  | none => rfl
  | some E1 => exact congrArg (TactileUnit_tl_toml.Option.some VEnv) (VInductDecl.addProjs_mirror d E1)

theorem VInductDecl.addTypesCtorsProjsRecs_mirror (d : VInductDecl) (E : Lean4Lean.VEnv) :
    VInductDecl.addTypesCtorsProjsRecs d (ofVEnv E) =
      ofOption (((toVInductDecl d).addTypesCtorsProjsRecs E).map ofVEnv) := by
  unfold VInductDecl.addTypesCtorsProjsRecs Lean4Lean.VInductDecl.addTypesCtorsProjsRecs
  rw [VInductDecl.addTypesCtorsProjs_mirror]
  cases (toVInductDecl d).addTypesCtorsProjs E with
  | none => rfl
  | some E1 => exact VInductDecl.addRecs_mirror d E1

theorem add_induct_mirror (E : Lean4Lean.VEnv) (d : VInductDecl) :
    add_induct (ofVEnv E) d = ofOption ((E.addInduct (toVInductDecl d)).map ofVEnv) := by
  unfold add_induct Lean4Lean.VEnv.addInduct
  rw [VInductDecl.addTypesCtorsProjsRecs_mirror]
  cases (toVInductDecl d).addTypesCtorsProjsRecs E with
  | none => rfl
  | some E1 => exact VInductDecl.addRules_mirror d E1

/-! ## Well-formed histories (`Theory/Typing/Env.lean`)

Up to the two premises tl leaves unspecified (`induct_decl_wf` and `induct_projection_stage`, both
`False`), `VDeclWF` and `VEnvWFDecls` are lean4lean's, rule for rule and both ways: the well-formed
environments of tl are those lean4lean reaches without an inductive declaration. -/

/-- The declarations tl admits while `VInductDecl.WF` and `ProjectionStage` are `False`. -/
def noInduct : Lean4Lean.VDecl → Prop
  | .induct _ => False
  | _ => True

theorem VDeclWF_rule (E : Lean4Lean.VEnv) (d : VDecl) (env2 : VEnv) (hd : noInduct (toVDecl d)) :
    VDeclWF (ofVEnv E) d env2 ↔ ∃ E2, Lean4Lean.VDecl.WF E (toVDecl d) E2 ∧ env2 = ofVEnv E2 := by
  cases d with
  | «axiom» ci => exact VDeclWF_axiom_rule E ci env2
  | «def» dv => exact VDeclWF_def_rule E dv env2
  | mutualDef cis => exact VDeclWF_mutualDef_rule E cis env2
  | «opaque» dv => exact VDeclWF_opaque_rule E dv env2
  | «example» dv => exact VDeclWF_example_rule E dv env2
  | quot => exact VDeclWF_quot_rule E env2
  | induct _ => exact False.elim hd

/-- The `induct` rule, up to its premise `VInductDecl.WF`. -/
theorem VDeclWF_induct_rule (E : Lean4Lean.VEnv) (decl : VInductDecl) (env2 : VEnv) :
    VDeclWF (ofVEnv E) (.induct decl) env2 ↔ induct_decl_wf (ofVEnv E) decl ∧
      ∃ E2, E.addInduct (toVInductDecl decl) = some E2 ∧ env2 = ofVEnv E2 := by
  constructor
  · intro h
    cases h
    rename_i hwf hadd
    rw [add_induct_mirror] at hadd
    exact ⟨hwf, of_ofOption_some hadd⟩
  · rintro ⟨hwf, E2, hadd, rfl⟩
    exact .induct _ _ _ hwf (by rw [add_induct_mirror, hadd]; rfl)

/-- The `inductProjections` rule, up to its premise `VInductDecl.ProjectionStage`. -/
theorem VEnvWFDecls_inductProjections_rule (E E2 : Lean4Lean.VEnv) (decl : VInductDecl) (ds : List VDecl)
    (hs : induct_projection_stage (ofVEnv E) decl (ofVEnv E2)) (h : VEnvWFDecls ds (ofVEnv E)) :
    VEnvWFDecls (.induct decl :: ds) (ofVEnv E2) :=
  .inductProjections _ _ _ _ hs h

/-- The `empty` and `decl` rules, both ways. -/
theorem VEnvWFDecls_rule (ds : List VDecl) (env : VEnv) :
    VEnvWFDecls ds env ↔ (∀ d ∈ ds.map toVDecl, noInduct d) ∧
      ∃ E, Lean4Lean.VEnv.WF' (ds.map toVDecl) E ∧ env = ofVEnv E := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨fun _ h => (List.not_mem_nil h).elim, _, .empty, VEnv.empty_mirror⟩
    | decl _ d _ _ hd _ ih =>
      obtain ⟨hn, E, hE, rfl⟩ := ih
      have hnd : noInduct (toVDecl d) := by
        cases d with
        | induct _ =>
          cases hd
          rename_i hwf _
          exact hwf.elim
        | _ => exact True.intro
      obtain ⟨E2, hd', rfl⟩ := (VDeclWF_rule E d _ hnd).1 hd
      exact ⟨List.forall_mem_cons.2 ⟨hnd, hn⟩, E2, .decl hd' hE, rfl⟩
    | inductProjections _ _ _ _ hs _ _ => exact hs.elim
  · rintro ⟨hn, E, hE, rfl⟩
    induction ds generalizing E with
    | nil =>
      rw [List.map_nil] at hE
      cases hE
      rw [← VEnv.empty_mirror]
      exact .empty
    | cons d ds ih =>
      rw [List.map_cons] at hn hE
      obtain ⟨hnd, hn⟩ := List.forall_mem_cons.1 hn
      generalize e : toVDecl d = d' at hnd hE
      cases hE with
      | decl hd hE =>
        rw [← e] at hnd hd
        exact .decl _ _ _ _ ((VDeclWF_rule _ d _ hnd).2 ⟨_, hd, rfl⟩) (ih hn _ hE)
      | inductProjections => exact False.elim hnd

theorem VEnv.WF_rule (env : VEnv) : VEnv.WF env ↔
    ∃ E, (∃ ds, (∀ d ∈ ds, noInduct d) ∧ Lean4Lean.VEnv.WF' ds E) ∧ env = ofVEnv E := by
  constructor
  · rintro ⟨ds, h⟩
    obtain ⟨hn, E, hE, rfl⟩ := (VEnvWFDecls_rule ds env).1 h
    exact ⟨E, ⟨_, hn, hE⟩, rfl⟩
  · rintro ⟨E, ⟨ds, hn, hE⟩, rfl⟩
    obtain ⟨ds', rfl⟩ := map_surj VDecl_mirror ds
    exact ⟨ds', (VEnvWFDecls_rule _ _).2 ⟨hn, E, hE, rfl⟩⟩

/-- Every tl-well-formed environment is a well-formed one of lean4lean's. -/
theorem VEnv.WF_sound (env : VEnv) (h : VEnv.WF env) : ∃ E, env = ofVEnv E ∧ Lean4Lean.VEnv.WF E := by
  obtain ⟨E, ⟨ds, _, hE⟩, h⟩ := (VEnv.WF_rule env).1 h
  exact ⟨E, h, ds, hE⟩

/-! ## Literals and reflection (`Verify/Typing/Expr.lean`) -/

theorem nat_name_mirror : toName nat_name = `Nat := rfl
theorem nat_zero_name_mirror : toName nat_zero_name = `Nat.zero := rfl
theorem nat_succ_name_mirror : toName nat_succ_name = `Nat.succ := rfl
theorem bool_name_mirror : toName bool_name = `Bool := rfl
theorem bool_true_name_mirror : toName bool_true_name = `Bool.true := rfl
theorem bool_false_name_mirror : toName bool_false_name = `Bool.false := rfl

theorem VExpr.nat_mirror : toExpr VExpr.nat = Lean4Lean.VExpr.nat := rfl
theorem VExpr.natZero_mirror : toExpr VExpr.natZero = Lean4Lean.VExpr.natZero := rfl
theorem VExpr.natSucc_mirror : toExpr VExpr.natSucc = Lean4Lean.VExpr.natSucc := rfl
theorem VExpr.natLit_mirror (n : Nat) : toExpr (VExpr.natLit n) = Lean4Lean.VExpr.natLit n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Lean4Lean.VExpr.app .natSucc) ih
theorem VExpr.bool_mirror : toExpr VExpr.bool = Lean4Lean.VExpr.bool := rfl
theorem VExpr.boolTrue_mirror : toExpr VExpr.boolTrue = Lean4Lean.VExpr.boolTrue := rfl
theorem VExpr.boolFalse_mirror : toExpr VExpr.boolFalse = Lean4Lean.VExpr.boolFalse := rfl
theorem VExpr.boolLit_mirror (b : Bool) : toExpr (VExpr.boolLit b) = Lean4Lean.VExpr.boolLit b := by
  cases b <;> rfl

theorem VEnv.ReflectsNatNatTerm_mirror (E : Lean4Lean.VEnv) (e : VExpr) (f : Nat → Nat) :
    VEnv.ReflectsNatNatTerm (ofVEnv E) e f ↔ E.ReflectsNatNat' (toExpr e) f := by
  refine and_congr (HasType_mirror E 0 [] e _) (forall_congr' fun a => ?_)
  rw [IsDefEqU_mirror]
  show E.IsDefEqU 0 [] (.app (toExpr e) (toExpr (VExpr.natLit a))) (toExpr (VExpr.natLit (f a))) ↔ _
  rw [VExpr.natLit_mirror, VExpr.natLit_mirror]

theorem VEnv.ReflectsNatNatNatTerm_mirror (E : Lean4Lean.VEnv) (e : VExpr) (f : Nat → Nat → Nat) :
    VEnv.ReflectsNatNatNatTerm (ofVEnv E) e f ↔ E.ReflectsNatNatNat' (toExpr e) f := by
  refine and_congr (HasType_mirror E 0 [] e _) (forall_congr' fun a => forall_congr' fun b => ?_)
  rw [IsDefEqU_mirror]
  show E.IsDefEqU 0 [] (.app (.app (toExpr e) (toExpr (VExpr.natLit a))) (toExpr (VExpr.natLit b)))
    (toExpr (VExpr.natLit (f a b))) ↔ _
  rw [VExpr.natLit_mirror, VExpr.natLit_mirror, VExpr.natLit_mirror]

theorem VEnv.ReflectsNatNatBoolTerm_mirror (E : Lean4Lean.VEnv) (e : VExpr) (f : Nat → Nat → Bool) :
    VEnv.ReflectsNatNatBoolTerm (ofVEnv E) e f ↔ E.ReflectsNatNatBool' (toExpr e) f := by
  refine and_congr (HasType_mirror E 0 [] e _) (forall_congr' fun a => forall_congr' fun b => ?_)
  rw [IsDefEqU_mirror]
  show E.IsDefEqU 0 [] (.app (.app (toExpr e) (toExpr (VExpr.natLit a))) (toExpr (VExpr.natLit b)))
    (toExpr (VExpr.boolLit (f a b))) ↔ _
  rw [VExpr.natLit_mirror, VExpr.natLit_mirror, VExpr.boolLit_mirror]

theorem VEnv.ReflectsNatNat_mirror (E : Lean4Lean.VEnv) (fc : VName) (f : Nat → Nat) :
    VEnv.ReflectsNatNat (ofVEnv E) fc f ↔ E.ReflectsNatNat (toName fc) f :=
  imp_congr (VEnv.contains_mirror E fc) (VEnv.ReflectsNatNatTerm_mirror E _ f)

theorem VEnv.ReflectsNatNatNat_mirror (E : Lean4Lean.VEnv) (fc : VName) (f : Nat → Nat → Nat) :
    VEnv.ReflectsNatNatNat (ofVEnv E) fc f ↔ E.ReflectsNatNatNat (toName fc) f :=
  imp_congr (VEnv.contains_mirror E fc) (VEnv.ReflectsNatNatNatTerm_mirror E _ f)

theorem VEnv.ReflectsNatNatBool_mirror (E : Lean4Lean.VEnv) (fc : VName) (f : Nat → Nat → Bool) :
    VEnv.ReflectsNatNatBool (ofVEnv E) fc f ↔ E.ReflectsNatNatBool (toName fc) f :=
  imp_congr (VEnv.contains_mirror E fc) (VEnv.ReflectsNatNatBoolTerm_mirror E _ f)

end TlMirror

tl_same_ctors TactileUnit_tl_toml.Option _root_.Option
tl_same_ctors TactileUnit_tl_toml.VName Lean.Name
tl_same_ctors TactileUnit_tl_toml.VLevel Lean4Lean.VLevel
tl_same_ctors TactileUnit_tl_toml.LeanLevel Lean.Level
tl_same_ctors TactileUnit_tl_toml.VExpr Lean4Lean.VExpr
tl_same_ctors TactileUnit_tl_toml.Lookup Lean4Lean.Lookup
tl_same_ctors TactileUnit_tl_toml.IsDefEq Lean4Lean.VEnv.IsDefEq
tl_same_ctors TactileUnit_tl_toml.IsDefEqCtx Lean4Lean.VEnv.IsDefEqCtx
tl_same_ctors TactileUnit_tl_toml.Pattern Lean4Lean.Pattern
tl_same_ctors TactileUnit_tl_toml.Matches Lean4Lean.Pattern.Matches
tl_same_ctors TactileUnit_tl_toml.PatRHS Lean4Lean.Pattern.RHS
tl_same_ctors TactileUnit_tl_toml.PatCheck Lean4Lean.Pattern.Check
tl_same_ctors TactileUnit_tl_toml.TemplateHeaded Lean4Lean.Pattern.RHS.TemplateHeaded
tl_same_ctors TactileUnit_tl_toml.VDecl Lean4Lean.VDecl
tl_same_ctors TactileUnit_tl_toml.SimplePattern Lean4Lean.SimplePattern
tl_same_ctors TactileUnit_tl_toml.VDeclWF Lean4Lean.VDecl.WF
tl_same_ctors TactileUnit_tl_toml.VEnvWFDecls Lean4Lean.VEnv.WF'

-- the names are those of the spec unit, also when the whole kernel unit is loaded
tl_coverage "TL_MIRROR_SPEC"
  -- structural equality behind `==`; lean4lean derives or does without it
  tl_only [VName.beq, VName.eq, VLevel.beq, VLevel.eq, VExpr.beq, VExpr.eq, VDefEq.beq, VDefEq.eq,
    levels_beq,
    -- `Copy::copy` of the spec's types, the identity
    VName.copy, VLevel.copy, VExpr.copy, VConstant.copy, VDefEq.copy, VProjectionInfo.copy,
    VProjectionEntry.copy, VPatCheck.copy, Pattern.copy, PatPath.copy, PatRHS.copy, PatCheck.copy,
    VPatRule.copy, VEnv.copy,
    -- the decision procedure the compiler builds for `==` on names' strings
    _string_bytes, _list_nat_dec_eq, _string_dec_eq,
    -- `Lookup` as a function, for `lookup_deterministic`
    lookup_ty,
    -- a side condition of a `pats` rule's instance, lean4lean's triple (`toTriple`)
    VPatCheck,
    -- the holes of all patterns (`Pattern.Path`, mirrored, cuts out each pattern's) and a hole's
    -- value, which lean4lean's total `m2` needs no default for
    PatPath, hole_value,
    -- the field projections `structEta` writes inline
    proj_fields,
    -- the parts of the quotient types, which lean4lean elaborates with `vconst`
    quot_rel, quot_app, quot_mk_app, eq_app, quot_lift_tele,
    -- T1's safe fragment of the declarations (ROADMAP.md), which lean4lean does not have
    AllowedAxiomName, SafeDecl, ValidDecl, ValidStreamFrom, ValidStream]
  -- spec/typing.tl: the remaining slice (ROADMAP.md). `VInductDecl.WF` and `ProjectionStage` are
  -- unspecified (`False`), so the judgments that use them are not yet lean4lean's; up to those two
  -- premises they are ("Well-formed histories" above)
  pending [induct_decl_wf, induct_projection_stage, VDeclWF, VEnvWFDecls, VEnv.WF]
