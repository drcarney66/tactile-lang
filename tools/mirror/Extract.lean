/- The kernel's soundness laws restated over lean4lean's definitions: how the kernel proof extracts
to Lean. `check.sh --extract` replays the whole kernel unit (the laws, proved in tl, checked again by
Lean's kernel), proves the mirror on it (Mirror.lean) and elaborates this file, where each law,
composed with the mirror lemmas, is a theorem about lean4lean's definitions. The level comparisons
are about the executable functions, as tlc models their code; lifting and instantiation are about
spec models of arena operations that change `self`, which no contract ties to the code yet. The
typing judgment is mirrored, so every law concluding `IsDefEq` or `HasType` carries over. -/
import Mirror
import Lean4Lean.Theory.Typing.Basic

set_option autoImplicit false

open TactileUnit_tl_toml TlMirror

namespace TlExtract

/-- `LevelArena::is_leq_fast` answers `true` only for `Lean4Lean.VLevel.LE` levels. -/
theorem is_leq_fast_LE (arena : LevelArena) (u v : Nat) (h : level_arena_wf arena)
    (hu : u < arena.1.length) (hv : v < arena.1.length) (hr : arena.is_leq_fast u v = true) :
    (toLevel (denote_level arena.1 u)).LE (toLevel (denote_level arena.1 v)) := by
  rw [← _list_len_mirror] at hu hv
  exact (VLevel.LE_mirror _ _).1 (exec_is_leq_fast_sound arena u v ⟨⟨⟨h, hu⟩, hv⟩, hr⟩)

/-- `LevelArena::is_eq_fast` answers `true` only for `Lean4Lean.VLevel.Equiv` levels. -/
theorem is_eq_fast_Equiv (arena : LevelArena) (u v : Nat) (h : level_arena_wf arena)
    (hu : u < arena.1.length) (hv : v < arena.1.length) (hr : arena.is_eq_fast u v = true) :
    (toLevel (denote_level arena.1 u)).Equiv (toLevel (denote_level arena.1 v)) := by
  rw [← _list_len_mirror] at hu hv
  exact (VLevel.Equiv_mirror _ _).1 (exec_is_eq_fast_sound arena u v ⟨⟨⟨h, hu⟩, hv⟩, hr⟩)

section Expr

variable (names : NameArena) (lvls : LevelArena) (arena : ExprArena) (id : Nat) (e : VExpr)
  (h : expr_arena_wf names lvls arena) (hid : id < arena.1.length)
  (he : denote_expr names.1 lvls.1 arena.1 id = TactileUnit_tl_toml.Option.some VExpr e)

include h hid he

/-- An expression the arena records as having no loose variable above `k` is closed at `k`. -/
theorem bvar_range_closed (k : Nat)
    (hr : (arena.2.getD id (ExprMeta.mk 0 false false)).1 ≤ k) : (toExpr e).ClosedN k := by
  rw [← _list_len_mirror] at hid
  rw [← _list_getD_mirror] at hr
  exact (VExpr.ClosedN_mirror _ _).1 (loose_bvar_range_sound names lvls arena id e k ⟨⟨⟨h, hid⟩, he⟩, hr⟩)

/-- Lifting in the arena is `Lean4Lean.VExpr.liftN`. -/
theorem lift_liftN (start delta : Nat) :
    ∃ r, lift_expr_spec names.1 lvls.1 arena.1 arena.2 id start delta =
        TactileUnit_tl_toml.Option.some VExpr r ∧
      toExpr r = Lean4Lean.VExpr.liftN delta (toExpr e) start := by
  rw [← _list_len_mirror] at hid
  exact ⟨_, lift_expr_sound names lvls arena id e start delta ⟨⟨h, hid⟩, he⟩,
    VExpr.liftN_mirror e delta start⟩

/-- Instantiating one variable in the arena is `Lean4Lean.VExpr.inst`. -/
theorem instantiate1_inst (arg : VExpr) :
    ∃ r, inst_rev_spec names.1 lvls.1 arena.1 arena.2 id [arg] 0 =
        TactileUnit_tl_toml.Option.some VExpr r ∧
      toExpr r = (toExpr e).inst (toExpr arg) := by
  rw [← _list_len_mirror] at hid
  exact ⟨_, instantiate1_sound names lvls arena id e arg ⟨⟨h, hid⟩, he⟩, VExpr.inst_mirror e arg⟩

/-- Instantiating several closed expressions in the arena is `Lean4Lean.VExpr.insts`. -/
theorem instantiate_rev_insts (subst : List VExpr) (hs : subst_closed subst) :
    ∃ r, inst_rev_spec names.1 lvls.1 arena.1 arena.2 id subst 0 =
        TactileUnit_tl_toml.Option.some VExpr r ∧
      toExpr r = (toExpr e).insts (subst.map toExpr) := by
  rw [← _list_len_mirror] at hid
  exact ⟨_, instantiate_rev_sound names lvls arena id e subst ⟨⟨⟨h, hid⟩, he⟩, hs⟩,
    VExpr.insts_mirror e subst⟩

/-- Instantiating universe parameters in the arena is `Lean4Lean.VExpr.instL`. -/
theorem inst_level_params_instL (ls : List VLevel) :
    ∃ r, inst_level_params_spec names.1 lvls.1 arena.1 arena.2 id ls =
        TactileUnit_tl_toml.Option.some VExpr r ∧
      toExpr r = (toExpr e).instL (ls.map toLevel) := by
  rw [← _list_len_mirror] at hid
  exact ⟨_, inst_level_params_sound names lvls arena id e ls ⟨⟨h, hid⟩, he⟩, VExpr.instL_mirror e ls⟩

end Expr

/-! ## The typing judgment

`IsDefEq` is mirrored (Mirror.lean), so each law concluding it is about every environment `E` that
covers the tl one, among them the image of any lean4lean environment (`ofVEnv_covers`). -/

theorem isDefEq_sound {env : VEnv} {E : Lean4Lean.VEnv} (C : Covers env E) (U : Nat) (ctx : List VExpr)
    (e1 e2 ty : VExpr) (h : IsDefEq env U ctx e1 e2 ty) :
    E.IsDefEq U (ctx.map toExpr) (toExpr e1) (toExpr e2) (toExpr ty) :=
  isDefEq_of_covers C h

theorem hasType_sound {env : VEnv} {E : Lean4Lean.VEnv} (C : Covers env E) (U : Nat) (ctx : List VExpr)
    (e ty : VExpr) (h : HasType env U ctx e ty) : E.HasType U (ctx.map toExpr) (toExpr e) (toExpr ty) :=
  isDefEq_of_covers C h

/-- A valid sequence of weak-head reduction steps is a definitional equality of lean4lean. -/
theorem whnf_steps_isDefEq (steps : WhnfSteps) {env : VEnv} {E : Lean4Lean.VEnv} (C : Covers env E) (U : Nat)
    (ctx : List VExpr) (e1 e2 ty : VExpr) (h : whnf_steps_valid steps env U ctx e1 e2 ty) :
    E.IsDefEq U (ctx.map toExpr) (toExpr e1) (toExpr e2) (toExpr ty) :=
  isDefEq_of_covers C (whnf_steps_sound steps env U ctx e1 e2 ty h)

/-! ## Reduction

The ι rule `VEnv.addRecRule` registers (`addInduct` does, for every recursor rule) reduces the
recursor applied to the constructor to the instantiated rule, when both sides are typed. -/

theorem addRecRule_iota {E E' : Lean4Lean.VEnv} (r : Lean4Lean.VRecursor) (ru : Lean4Lean.VRecRule)
    (hE : E.addRecRule r ru = some E') (U : Nat) (Γ : List Lean4Lean.VExpr) (ls ctorLs : List Lean4Lean.VLevel)
    (recArgs ctorArgs : List Lean4Lean.VExpr) (A : Lean4Lean.VExpr)
    (hr : recArgs.length = r.getMajorIdx) (hc : ctorArgs.length = ru.ctorParams + ru.nfields)
    (h1 : E'.HasType U Γ (.app ((Lean4Lean.VExpr.const r.name ls).mkApps recArgs)
      ((Lean4Lean.VExpr.const ru.ctor ctorLs).mkApps ctorArgs)) A)
    (h2 : E'.HasType U Γ (((ru.rhs.instL ls).mkApps (recArgs.take r.getFirstIndexIdx)).mkApps
      (ctorArgs.drop ru.ctorParams)) A) :
    E'.IsDefEq U Γ (.app ((Lean4Lean.VExpr.const r.name ls).mkApps recArgs)
        ((Lean4Lean.VExpr.const ru.ctor ctorLs).mkApps ctorArgs))
      (((ru.rhs.instL ls).mkApps (recArgs.take r.getFirstIndexIdx)).mkApps (ctorArgs.drop ru.ctorParams)) A := by
  obtain ⟨t, rfl⟩ := VRecursor_mirror r
  obtain ⟨s, rfl⟩ := VRecRule_mirror ru
  have hclosed : VExpr.closedN_dec s.4 0 = true := by
    refine (VExpr.closedN_dec_mirror _ _).2 ?_
    unfold Lean4Lean.VEnv.addRecRule at hE
    split at hE
    · assumption
    · cases hE
  have hadd := VEnv.add_rec_rule_mirror E t s
  rw [hE] at hadd
  have h := add_rec_rule_iota (ofVEnv E) t s _ _ hclosed rfl rfl
  have hpat : (ofVEnv E').3 (iota_rule t s) := by
    have he : TactileUnit_tl_toml.Option.some VEnv _ = .some VEnv (ofVEnv E') := h.1.symm.trans hadd
    injection he with he
    rw [← he, h.2]
    exact Or.inl rfl
  have hred : ofExpr (.app ((Lean4Lean.VExpr.const (toVRecursor t).name ls).mkApps recArgs)
        ((Lean4Lean.VExpr.const (toVRecRule s).ctor ctorLs).mkApps ctorArgs)) =
      iota_redex t.1.2 (ls.map ofLevel) (recArgs.map ofExpr) s.1 (ctorLs.map ofLevel) (ctorArgs.map ofExpr) := by
    refine toExpr_inj ?_
    rw [toExpr_ofExpr]
    show _ = Lean4Lean.VExpr.app (toExpr (VExpr.mkApps _ _)) (toExpr (VExpr.mkApps _ _))
    rw [VExpr.mkApps_mirror, VExpr.mkApps_mirror, map_toExpr_ofExpr, map_toExpr_ofExpr]
    show _ = Lean4Lean.VExpr.app (Lean4Lean.VExpr.mkApps (.const (toName t.1.2) ((ls.map ofLevel).map toLevel)) recArgs)
      (Lean4Lean.VExpr.mkApps (.const (toName s.1) ((ctorLs.map ofLevel).map toLevel)) ctorArgs)
    rw [map_toLevel_ofLevel, map_toLevel_ofLevel]
    rfl
  have hrhs : ofExpr ((((toVRecRule s).rhs.instL ls).mkApps (recArgs.take (toVRecursor t).getFirstIndexIdx)).mkApps
        (ctorArgs.drop (toVRecRule s).ctorParams)) =
      iota_reduct s.4 (ls.map ofLevel) ((recArgs.map ofExpr).take t.getFirstIndexIdx) ((ctorArgs.map ofExpr).drop s.2) := by
    refine toExpr_inj ?_
    rw [toExpr_ofExpr]
    show _ = toExpr (VExpr.mkApps (VExpr.mkApps (VExpr.instL s.4 (ls.map ofLevel)) _) _)
    rw [VExpr.mkApps_mirror, VExpr.mkApps_mirror, VExpr.instL_mirror, map_toLevel_ofLevel, List.map_take,
      List.map_drop, map_toExpr_ofExpr, map_toExpr_ofExpr]
    rfl
  have hn : t.getFirstIndexIdx ≤ recArgs.length := by
    rw [hr]
    exact Nat.le_add_right _ _
  have hd := whnf_iota_sound (ofVEnv E') U (Γ.map ofExpr) t s (ls.map ofLevel) (ctorLs.map ofLevel)
    (recArgs.map ofExpr) (ctorArgs.map ofExpr) ((recArgs.map ofExpr).take t.getFirstIndexIdx)
    ((ctorArgs.map ofExpr).drop s.2) (ofExpr A) hpat
    (by rw [_list_len_mirror, List.length_map]; exact hr)
    (by rw [_list_len_mirror, List.length_map]; exact hc)
    (by rw [_list_len_mirror, List.length_take, List.length_map]; exact Nat.min_eq_left hn)
    (fun i hi => by
      rw [_list_len_mirror, List.length_take] at hi
      simp only [_list_getD_mirror, List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))])
    (by
      rw [_list_len_mirror, List.length_drop, List.length_map, hc]
      exact Nat.add_sub_cancel_left _ _)
    (fun j _ => by
      simp only [_list_getD_mirror, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rfl)
    (hred ▸ isDefEq_of_lean4lean h1) (hrhs ▸ isDefEq_of_lean4lean h2)
  have := isDefEq_of_covers (ofVEnv_covers E') hd
  rwa [← hred, ← hrhs, toExpr_ofExpr, toExpr_ofExpr, toExpr_ofExpr, map_toExpr_ofExpr] at this

end TlExtract

tl_standard_axioms TlExtract.is_leq_fast_LE TlExtract.is_eq_fast_Equiv TlExtract.bvar_range_closed
  TlExtract.lift_liftN TlExtract.instantiate1_inst TlExtract.instantiate_rev_insts
  TlExtract.inst_level_params_instL TlExtract.isDefEq_sound TlExtract.hasType_sound
  TlExtract.whnf_steps_isDefEq TlExtract.addRecRule_iota
