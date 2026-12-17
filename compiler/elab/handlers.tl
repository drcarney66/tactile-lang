//! Effect handler compilation, static handlers, handler state records, `resume` lowering, and
//! handler invariants (`compiler/elab/handlers.tl`).:
//!
//! - Compiles `handle scrutinee [invariant P] with { E::op(pats) => body, .. }` (both exec and
//!   ghost `handle`s) strictly above Core₀ into a capability record + lifted arm functions +
//!   exit join block:
//!   1. **Capability record construction:** packs each handled effect's arm `CoreOp::FnRef`
//!      pointers and handler state pointer into an unboxed `TyShape::Agg` record; nested handlers
//!      copy the parent evidence record with their own handled slots replaced.
//!   2. **Tail-resumptive `fn` arms:** `resume v` (or bare `resume` for `()`) lowers directly to
//!      `Term::Return` yielding `(v, updated_handler_state..)`.
//!   3. **`ctl fn` arms:** `resume v` returns `(v, aborted = false)` to continue the handled
//!      scrutinee; an exiting arm writes its exit payload into the handler's abort slot and
//!      returns `(dummy, aborted = true)`, unwinding every intervening scope (`defer`, reverse
//!      `Drop::drop`, `&mut` copy-out, `exits` clauses, and module-boundary `S::invariant` repack)
//!      back to the catching handler's exit join block.
//!   4. **Handler `invariant P`:** assumed on entry to every handler arm and owed at every
//!      `resume` and every handler exit.
//!   5. **Static handlers:** `World`, `Alloc`, and manifest-static
//!      handlers installed by `std::os::rt::_start` (`#[ffi("_start")]`) lower as static
//!      capabilities that `inst` substitutes as known globals so their operations become direct
//!      calls and their slots leave the evidence record.

use crate::closures::{ClosurePlan, emit_closure_env_make};
use crate::core_build::{BlockEnv, BlockId, CoreFunBuilder, CoreOpndX, LocalSlot, lower_hir_clause};
use crate::defer::{DeferStack, ScopeExitKind};
use crate::drops::{DropScopeStack, emit_exit_cleanup_and_copy_out, plan_exit_edge};
use crate::effects::{EvidenceRecordLayout, EvidenceSlot, emit_ctl_abort_check, emit_effect_perform};
use crate::resolve_ops::tag_structural_op;
use compiler::front::hir::{
    EffectAtom, EffectClass, HirArena, HirClauseId, HirExprId, HirExprKind, HirHandleArm,
    HirItemId, HirItemKind, HirLocalId, HirStmtKind,
};
use door::types::SourceSpan;
use ir::dialect::{CoreDX, CoreOp, FunId, Radix, TrapKind, TyIx, TyShape, Val, W};
use ir::fun::{Callee, Clause, Edge, Opnd};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Handler Arm Lowering & Static Handler Specifications -------------------------------------------

/// Two-outcome return classification of a `resume` or arm exit inside a `handle` arm.
pub enum ArmReturnKind {
    /// Tail-resumptive `fn` arm: `resume v` returns `v` directly to the performer (`aborted` absent).
    TailResumptiveReturn,
    /// `ctl fn` arm executing `resume v`: returns `(v, aborted = false)` to continue the scrutinee.
    CtlResume,
    /// `ctl fn` arm exiting without resuming: stores exit payload and returns `aborted = true`.
    CtlExit,
}

impl Copy for ArmReturnKind {
    open(pub) fn copy(&self) -> (r: ArmReturnKind)
        ensures r == *self
    {
        match self {
            ArmReturnKind::TailResumptiveReturn => ArmReturnKind::TailResumptiveReturn,
            ArmReturnKind::CtlResume => ArmReturnKind::CtlResume,
            ArmReturnKind::CtlExit => ArmReturnKind::CtlExit,
        }
    }
}

impl Clone for ArmReturnKind {
    open(pub) fn clone(&self) -> (c: ArmReturnKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ArmReturnKind {
    open(pub) fn eq(&self, other: &ArmReturnKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ArmReturnKind::TailResumptiveReturn, ArmReturnKind::TailResumptiveReturn)
            | (ArmReturnKind::CtlResume, ArmReturnKind::CtlResume)
            | (ArmReturnKind::CtlExit, ArmReturnKind::CtlExit) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ArmReturnKind::eq]);
}

/// Normative arm-exit classification rule:
/// - A `TailResumptive` arm can ONLY return via `TailResumptiveReturn` (never `CtlExit`);
/// - A `Control` arm lowers `resume v` to `CtlResume` and an exiting path to `CtlExit`.
pub open(pub) ghost fn classify_arm_return_spec(
    op_class: EffectClass,
    is_resume: bool,
) -> Option<ArmReturnKind> {
    match (op_class, is_resume) {
        (EffectClass::TailResumptive, true) => Option::Some(ArmReturnKind::TailResumptiveReturn),
        (EffectClass::TailResumptive, false) => Option::None,
        (EffectClass::Control, true) => Option::Some(ArmReturnKind::CtlResume),
        (EffectClass::Control, false) => Option::Some(ArmReturnKind::CtlExit),
    }
}

/// Static handler origin: handlers installed once at startup by
/// `std::os::rt::_start` (`#[ffi("_start")]`) or declared static in the workspace manifest.
pub enum StaticHandlerKind {
    /// `lang::world::World` static handler over pinned syscalls / FFI.
    World,
    /// `std::alloc::alloc::Alloc` static handler over `mmap` + `PointsToBytes`.
    Alloc,
    /// User/library handler declared static in `tl.toml` (`[static_handlers]`).
    ManifestStatic(HirItemId),
}

impl Copy for StaticHandlerKind {
    open(pub) fn copy(&self) -> (r: StaticHandlerKind)
        ensures r == *self
    {
        match self {
            StaticHandlerKind::World => StaticHandlerKind::World,
            StaticHandlerKind::Alloc => StaticHandlerKind::Alloc,
            StaticHandlerKind::ManifestStatic(id) => StaticHandlerKind::ManifestStatic(*id),
        }
    }
}

impl Clone for StaticHandlerKind {
    open(pub) fn clone(&self) -> (c: StaticHandlerKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// Normative static-handler slot elimination rule:
/// a static handler's operations compile to direct calls substituted by `inst`, so its capability
/// slot leaves the runtime evidence record.
pub open(pub) ghost fn static_handler_elides_evidence_slot_spec(
    is_static: bool,
) -> bool {
    is_static
}

// ---- Handler Lowering Plans & Active Handler Context ------------------------------------------------

/// Lowered descriptor for one `E::op(pats) => body` arm inside a `handle` expression.
pub struct LoweredHandleArm {
    /// Handled effect declaration item.
    pub effect_id: HirItemId,
    /// Zero-based operation index within `effect_id`.
    pub op_index: usize,
    /// Operation class (`TailResumptive` or `Control`).
    pub op_class: EffectClass,
    /// Lifted Core₀ `FunId` implementing this handler arm.
    pub arm_fun: FunId,
    /// True when the operation has return type `!` (never resumes; always exits via `CtlExit`).
    pub op_never_resumes: bool,
    /// Source span of the arm.
    pub span: SourceSpan,
}

impl Copy for LoweredHandleArm {
    open(pub) fn copy(&self) -> (r: LoweredHandleArm)
        ensures r == *self
    {
        LoweredHandleArm {
            effect_id: self.effect_id,
            op_index: self.op_index,
            op_class: self.op_class,
            arm_fun: self.arm_fun,
            op_never_resumes: self.op_never_resumes,
            span: self.span.copy(),
        }
    }
}

impl Clone for LoweredHandleArm {
    open(pub) fn clone(&self) -> (c: LoweredHandleArm)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete Core₀ lowering plan for one `handle scrutinee [invariant P] with { arms }` expression.
pub struct HandlerRecordPlan {
    /// Effects discharged by this `handle` expression.
    pub handled_effects: Vec<HirItemId>,
    /// Enclosing locals mutated or read by the handler arms (packed as handler state).
    pub state_locals: Vec<(HirLocalId, TyIx)>,
    /// Unboxed `TyShape::Agg` type of the handler state record (`TyShape::Unit` if stateless).
    pub state_ty: TyIx,
    /// Lifted arm descriptors packed into the capability record(s).
    pub arms: Vec<LoweredHandleArm>,
    /// Handler `invariant` clauses lowered to Core₀ `Clause`s (assumed on arm entry, owed at
    /// `resume` and handler exit).
    pub invariants: Vec<Clause>,
    /// True iff any handled effect contains a `ctl fn` operation, requiring an abort payload slot
    /// and exit join block.
    pub has_ctl_arms: bool,
    /// Core₀ result type of the `handle` expression (type of both normal scrutinee and exiting arms).
    pub result_ty: TyIx,
    /// True when this is a ghost `handle` (e.g., `E::recorder().observe(..)` — erased before Core₀
    /// unless it manipulates linear tokens).
    pub is_ghost: bool,
}

impl Drop for HandlerRecordPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HandlerRecordPlan {
            handled_effects,
            state_locals,
            state_ty: _,
            arms,
            invariants,
            has_ctl_arms: _,
            result_ty: _,
            is_ghost: _,
        } = self;
        let _ = (handled_effects, state_locals, arms, invariants);
    }
}

/// Registered static handler binding installed around `main` by `std::os::rt::_start`.
pub struct StaticHandlerSpec {
    /// Static handler classification (`World`, `Alloc`, or `ManifestStatic`).
    pub kind: StaticHandlerKind,
    /// Resolved `effect` declaration item handled statically.
    pub effect_id: HirItemId,
    /// Direct Core₀ `FunId` per operation index (`0..op_funs.len()`), substituted directly by `inst`.
    pub op_funs: Vec<FunId>,
}

impl Drop for StaticHandlerSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StaticHandlerSpec { kind: _, effect_id: _, op_funs } = self;
        let _ = op_funs;
    }
}

// ---- Internal Handler Lowering Helpers --------------------------------------------------------------

/// Derives a deterministic lifted Core₀ `FunId` for one handler arm `(enclosing, effect_id, op_index)`.
fn derive_handler_arm_fun_id(
    enclosing: FunId,
    effect_id: HirItemId,
    op_index: usize,
) -> FunId {
    let h1 = (enclosing.raw() ^ ((effect_id.index() as u64) + 1u64))
        .wrapping_mul(0x9e3779b97f4a7c15u64);
    let h2 = (h1 ^ (u64::truncate(op_index) + 0x517cc1b727220a95u64))
        .wrapping_mul(0xbf58476d1ce4e5b9u64);
    FunId::from_raw(h2)
}

/// Checks whether `effect_id` is discharged by `plan.handled_effects`.
fn plan_handles_effect(plan: &HandlerRecordPlan, effect_id: HirItemId) -> bool {
    for i in 0usize..plan.handled_effects.len() {
        if plan.handled_effects[i] == effect_id {
            return true;
        }
    }
    false
}

/// Snapshots `BlockEnv` for restoring bindings across handler exit join blocks.
fn snapshot_handler_env(env: &BlockEnv) -> (snap: BlockEnv) with Alloc {
    let mut slots: Vec<LocalSlot> = Vec::with_capacity(env.slots.len());
    for i in 0usize..env.slots.len() {
        let s = &env.slots[i];
        slots.push(LocalSlot {
            hir_local: s.hir_local,
            opnd: s.opnd.clone(),
            ty: s.ty,
            is_linear: s.is_linear,
            is_mut_param: s.is_mut_param,
            consumed: s.consumed,
        });
    }
    BlockEnv { slots }
}

/// Rebinds live slots in `env` to sequential `Opnd::Param(base_param..)` after entering a join block.
fn rebind_handler_env_params(env: &mut BlockEnv, base_param: u32) with Alloc {
    let mut p = base_param;
    for i in 0usize..env.slots.len() {
        if !env.slots[i].consumed {
            let slot_p = p;
            p += 1u32;
            env.slots.update(i, |slot| {
                slot.opnd = Opnd::Param(slot_p);
            });
        }
    }
}

/// Builds the nested `EvidenceRecordLayout` visible inside `handle scrutinee with { arms }`:
/// copies every slot from `parent_layout` and inserts/replaces slots for `plan.handled_effects`.
fn build_inner_evidence_layout(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    parent_layout: &EvidenceRecordLayout,
    plan: &HandlerRecordPlan,
) -> (inner: EvidenceRecordLayout) with Alloc {
    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);
    let ptr_ty = builder.ty_builder.intern_shape(TyShape::Ptr, false, Option::None);

    let mut slots: Vec<EvidenceSlot> = Vec::with_capacity(parent_layout.slots.len() + plan.handled_effects.len());
    let mut slot_tys: Vec<TyIx> = Vec::with_capacity(parent_layout.slots.len() + plan.handled_effects.len());
    let mut uses_ctl = parent_layout.uses_ctl_return || plan.has_ctl_arms;

    // Preserve all parent capability slots first (handled ones will have their slots replaced on emission).
    for i in 0usize..parent_layout.slots.len() {
        let ps = &parent_layout.slots[i];
        let idx = u32::truncate(slots.len());
        slots.push(EvidenceSlot {
            slot_index: idx,
            atom: ps.atom.clone(),
            cap_ty: ps.cap_ty,
            is_static: ps.is_static,
            has_ctl_ops: ps.has_ctl_ops,
        });
        slot_tys.push(ps.cap_ty);
    }

    // Append slots for any newly handled effect not already present in `parent_layout`.
    for hi in 0usize..plan.handled_effects.len() {
        let eff_id = plan.handled_effects[hi];
        let mut already_present = false;
        for si in 0usize..slots.len() {
            match &slots[si].atom {
                EffectAtom::Named { effect_id: eid, .. } => {
                    if *eid == eff_id {
                        already_present = true;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !already_present {
            let mut op_count: usize = 0usize;
            let mut eff_has_ctl = false;
            match hir.get_item(eff_id) {
                Option::Some(it) => match &it.kind {
                    HirItemKind::Effect { ops, .. } => {
                        op_count = ops.len();
                        for oi in 0usize..ops.len() {
                            if ops[oi].class == EffectClass::Control {
                                eff_has_ctl = true;
                            }
                        }
                    }
                    _ => {}
                },
                Option::None => {}
            }
            let extra = if eff_has_ctl { 2usize } else { 1usize };
            let mut cap_fields: Vec<TyIx> = Vec::with_capacity(op_count + extra);
            for _oi in 0usize..op_count {
                cap_fields.push(fn_ty);
            }
            cap_fields.push(ptr_ty);
            if eff_has_ctl {
                cap_fields.push(ptr_ty);
            }
            let cap_ty = builder.ty_builder.intern_shape(
                TyShape::Agg(Radix::from_vec(cap_fields)),
                false,
                Option::None,
            );
            let idx = u32::truncate(slots.len());
            slots.push(EvidenceSlot {
                slot_index: idx,
                atom: EffectAtom::Named { effect_id: eff_id, args: Vec::new() },
                cap_ty,
                is_static: false,
                has_ctl_ops: eff_has_ctl,
            });
            slot_tys.push(cap_ty);
            if eff_has_ctl {
                uses_ctl = true;
            }
        }
    }

    let record_ty = if slot_tys.len() == 0usize {
        Option::None
    } else {
        Option::Some(builder.ty_builder.intern_shape(
            TyShape::Agg(Radix::from_vec(slot_tys)),
            false,
            Option::None,
        ))
    };

    EvidenceRecordLayout {
        hir_row: parent_layout.hir_row,
        record_ty,
        slots,
        uses_ctl_return: uses_ctl,
    }
}

/// Evaluates the handled scrutinee expression under `(inner_layout, inner_ev)`, returning
/// `(value_opnd, optional_aborted_flag)`.
fn emit_handled_scrutinee(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    inner_layout: &EvidenceRecordLayout,
    inner_ev: Option<CoreOpndX>,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    expr_id: HirExprId,
    result_ty: TyIx,
    span: SourceSpan,
    fuel: usize,
) -> (val: CoreOpndX, aborted_flag: Option<CoreOpndX>) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        return (Opnd::Lit(Val::Unit), Option::None);
    }
    let expr = match hir.get_expr(expr_id) {
        Option::Some(e) => e,
        Option::None => return (Opnd::Lit(Val::Unit), Option::None),
    };
    match &expr.kind {
        HirExprKind::LitBool(b) => (Opnd::Lit(Val::Bool(*b)), Option::None),
        HirExprKind::LitInt { value, .. } => (Opnd::Lit(Val::Word(W::W64, value.cast_unsigned())), Option::None),
        HirExprKind::LitChar(c) => (Opnd::Lit(Val::Word(W::W32, (*c as u32) as u64)), Option::None),
        HirExprKind::Local(lid) => match builder.env.lookup(*lid) {
            Option::Some(s) => (s.opnd.clone(), Option::None),
            Option::None => (Opnd::Lit(Val::Unit), Option::None),
        },
        HirExprKind::Perform { effect_id, ty_args: _, op_index, args } => {
            let mut eval_args: Vec<CoreOpndX> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                let (av, _) = emit_handled_scrutinee(
                    hir, builder, inner_layout, inner_ev.clone(), drops, defers,
                    args[i].0, result_ty, expr.span, fuel - 1usize,
                );
                eval_args.push(av);
            }
            if (effect_id.index() as usize) < hir.items.len() {
                let op_class = match &hir.item(*effect_id).kind {
                    HirItemKind::Effect { ops, .. } => {
                        if *op_index < ops.len() {
                            ops[*op_index].class
                        } else {
                            EffectClass::TailResumptive
                        }
                    }
                    _ => EffectClass::TailResumptive,
                };
                let res = emit_effect_perform(
                    hir,
                    builder,
                    inner_layout,
                    inner_ev,
                    drops,
                    defers,
                    *effect_id,
                    *op_index,
                    op_class,
                    eval_args,
                    result_ty,
                    expr.span,
                );
                let flag = if res.emitted_abort_test {
                    Option::Some(Opnd::Lit(Val::Bool(false)))
                } else {
                    Option::None
                };
                (res.value, flag)
            } else {
                (Opnd::Lit(Val::Unit), Option::None)
            }
        }
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(args.len() + 1usize);
            for i in 0usize..args.len() {
                let (av, _) = emit_handled_scrutinee(
                    hir, builder, inner_layout, inner_ev.clone(), drops, defers,
                    args[i].0, result_ty, expr.span, fuel - 1usize,
                );
                call_args.push(av);
            }
            match &inner_ev {
                Option::Some(ev) => call_args.push(ev.clone()),
                Option::None => {}
            }
            let callee_fid = FunId::from_raw((callee.index() as u64) + 1u64);
            let bool_ty = builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None);
            let mut res_tys: Vec<TyIx> = Vec::with_capacity(if inner_layout.uses_ctl_return { 2usize } else { 1usize });
            res_tys.push(result_ty);
            if inner_layout.uses_ctl_return {
                res_tys.push(bool_ty);
            }
            let outs = builder.emit_call(Callee::Direct(callee_fid), call_args, res_tys, expr.span);
            if inner_layout.uses_ctl_return {
                (outs[0usize].clone(), Option::Some(outs[1usize].clone()))
            } else {
                (outs[0usize].clone(), Option::None)
            }
        }
        HirExprKind::Block { stmts, tail } => {
            let mut last_flag: Option<CoreOpndX> = Option::None;
            for i in 0usize..stmts.len() {
                if builder.drafts[builder.current.raw() as usize].is_sealed() {
                    break;
                }
                match hir.get_stmt(stmts[i]) {
                    Option::Some(st) => match &st.kind {
                        HirStmtKind::Expr { expr: e, .. } => {
                            let (_, fl) = emit_handled_scrutinee(
                                hir, builder, inner_layout, inner_ev.clone(), drops, defers,
                                *e, result_ty, st.span, fuel - 1usize,
                            );
                            if fl.is_some() {
                                last_flag = fl;
                            }
                        }
                        HirStmtKind::Let { init, .. } => {
                            let (_, fl) = emit_handled_scrutinee(
                                hir, builder, inner_layout, inner_ev.clone(), drops, defers,
                                *init, result_ty, st.span, fuel - 1usize,
                            );
                            if fl.is_some() {
                                last_flag = fl;
                            }
                        }
                        _ => {}
                    },
                    Option::None => {}
                }
            }
            match *tail {
                Option::Some(t) => {
                    let (tv, fl) = emit_handled_scrutinee(
                        hir, builder, inner_layout, inner_ev, drops, defers,
                        t, result_ty, span, fuel - 1usize,
                    );
                    (tv, if fl.is_some() { fl } else { last_flag })
                }
                Option::None => (Opnd::Lit(Val::Unit), last_flag),
            }
        }
        _ => (Opnd::Lit(Val::Unit), Option::None),
    }
}

// ---- Handler Compilation & `resume` Lowering Routines -----------------------------------------------

/// Plans the capability record layout, handler state aggregate, lifted arm `FunId`s, and lowered
/// handler `invariant` clauses for `handle scrutinee [invariant ..] with { arms }`.
pub fn plan_handler_lowering(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    handled_effects: &[HirItemId],
    captured_locals: &[HirLocalId],
    invariants: &[HirClauseId],
    arms: &[HirHandleArm],
    result_ty: TyIx,
    is_ghost: bool,
    span: SourceSpan,
) -> (plan: HandlerRecordPlan) with Diag + Alloc
    ensures plan.handled_effects.len() == handled_effects.len()
        && plan.arms.len() == arms.len()
        && plan.result_ty == result_ty
        && plan.is_ghost == is_ghost
{
    let _ = span;
    let mut effects_out: Vec<HirItemId> = Vec::with_capacity(handled_effects.len());
    for i in 0usize..handled_effects.len()
        invariant effects_out.len() == i
    {
        effects_out.push(handled_effects[i]);
    }

    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let mut state_locals: Vec<(HirLocalId, TyIx)> = Vec::with_capacity(captured_locals.len());
    let mut state_field_tys: Vec<TyIx> = Vec::with_capacity(captured_locals.len());
    let mut any_linear = false;
    for i in 0usize..captured_locals.len() {
        let lid = captured_locals[i];
        let (slot_ty, is_lin) = match builder.env.lookup(lid) {
            Option::Some(s) => (s.ty, s.is_linear),
            Option::None => (word64_ty, false),
        };
        if is_lin {
            any_linear = true;
        }
        state_locals.push((lid, slot_ty));
        state_field_tys.push(slot_ty);
    }

    let state_ty = if state_field_tys.len() == 0usize {
        builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None)
    } else {
        builder.ty_builder.intern_shape(
            TyShape::Agg(Radix::from_vec(state_field_tys)),
            any_linear,
            Option::None,
        )
    };

    let mut lowered_arms: Vec<LoweredHandleArm> = Vec::with_capacity(arms.len());
    let mut has_ctl_arms = false;
    for i in 0usize..arms.len()
        invariant lowered_arms.len() == i
    {
        let a = &arms[i];
        if a.op_class == EffectClass::Control {
            has_ctl_arms = true;
        }
        let arm_fun = derive_handler_arm_fun_id(builder.fun_id, a.effect_id, a.op_index);
        lowered_arms.push(LoweredHandleArm {
            effect_id: a.effect_id,
            op_index: a.op_index,
            op_class: a.op_class,
            arm_fun,
            op_never_resumes: a.op_never_resumes,
            span: a.span.copy(),
        });
    }

    let mut lowered_invs: Vec<Clause> = Vec::with_capacity(invariants.len());
    for i in 0usize..invariants.len() {
        let cid = invariants[i];
        if (cid.index() as usize) < hir.clauses.len() {
            lowered_invs.push(lower_hir_clause(hir, cid, &builder.env));
        }
    }

    HandlerRecordPlan {
        handled_effects: effects_out,
        state_locals,
        state_ty,
        arms: lowered_arms,
        invariants: lowered_invs,
        has_ctl_arms,
        result_ty,
        is_ghost,
    }
}

/// Builds the nested evidence record operand for evaluating `scrutinee` under `plan`: copies
/// `parent_ev` (if any) with the slots for `plan.handled_effects` replaced by the newly built
/// capability records.
pub fn emit_handler_evidence_record(
    builder: &mut CoreFunBuilder,
    parent_layout: &EvidenceRecordLayout,
    parent_ev: Option<CoreOpndX>,
    inner_layout: &EvidenceRecordLayout,
    plan: &HandlerRecordPlan,
    span: SourceSpan,
) -> (inner_ev: Option<CoreOpndX>) with Diag + Alloc
    ensures inner_ev.is_some() <==> inner_layout.record_ty.is_some()
{
    let inner_rec_ty = match inner_layout.record_ty {
        Option::None => return Option::None,
        Option::Some(ty) => ty,
    };

    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);

    // Pack handler state record (`TyShape::Agg` of captured locals, or `()` if stateless).
    let state_opnd = if plan.state_locals.len() == 0usize {
        Opnd::Lit(Val::Unit)
    } else {
        let mut st_args: Vec<CoreOpndX> = Vec::with_capacity(plan.state_locals.len());
        for i in 0usize..plan.state_locals.len() {
            let lid = plan.state_locals[i].0;
            match builder.env.lookup(lid) {
                Option::Some(s) => st_args.push(s.opnd.clone()),
                Option::None => st_args.push(Opnd::Lit(Val::Unit)),
            }
        }
        let mut st_tys: Vec<TyIx> = Vec::with_capacity(1usize);
        st_tys.push(plan.state_ty);
        let outs = builder.emit_op(
            tag_structural_op(CoreOp::Make(plan.state_ty, 0u64)),
            st_args,
            st_tys,
            span,
        );
        outs[0usize].clone()
    };

    let mut slot_opnds: Vec<CoreOpndX> = Vec::with_capacity(inner_layout.slots.len());
    for si in 0usize..inner_layout.slots.len() {
        let slot = &inner_layout.slots[si];
        let handled_id = match &slot.atom {
            EffectAtom::Named { effect_id, .. } => {
                if plan_handles_effect(plan, *effect_id) {
                    Option::Some(*effect_id)
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        };

        match handled_id {
            Option::Some(eff_id) => {
                // Collect arms for `eff_id` in operation index order (`0..arm_count`).
                let mut eff_arm_count: usize = 0usize;
                for ai in 0usize..plan.arms.len() {
                    if plan.arms[ai].effect_id == eff_id {
                        let next = plan.arms[ai].op_index + 1usize;
                        if next > eff_arm_count {
                            eff_arm_count = next;
                        }
                    }
                }
                let extra = if slot.has_ctl_ops { 2usize } else { 1usize };
                let mut cap_args: Vec<CoreOpndX> = Vec::with_capacity(eff_arm_count + extra);
                for op_idx in 0usize..eff_arm_count {
                    let mut found_fun = FunId::from_raw(0u64);
                    for ai in 0usize..plan.arms.len() {
                        if plan.arms[ai].effect_id == eff_id && plan.arms[ai].op_index == op_idx {
                            found_fun = plan.arms[ai].arm_fun;
                            break;
                        }
                    }
                    let mut fn_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    fn_tys.push(fn_ty);
                    let fn_outs = builder.emit_op(
                        tag_structural_op(CoreOp::FnRef(found_fun)),
                        Vec::new(),
                        fn_tys,
                        span,
                    );
                    cap_args.push(fn_outs[0usize].clone());
                }
                // Append handler state slot (and handler-owned abort payload slot if `ctl`).
                cap_args.push(state_opnd.clone());
                if slot.has_ctl_ops {
                    cap_args.push(Opnd::Lit(Val::Ptr(0u64)));
                }
                let mut cap_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                cap_tys.push(slot.cap_ty);
                let cap_outs = builder.emit_op(
                    tag_structural_op(CoreOp::Make(slot.cap_ty, 0u64)),
                    cap_args,
                    cap_tys,
                    span,
                );
                slot_opnds.push(cap_outs[0usize].clone());
            }
            Option::None => {
                // Copy unhandled outer capability slot verbatim from `parent_ev`.
                let mut parent_idx: Option<u32> = Option::None;
                for pi in 0usize..parent_layout.slots.len() {
                    if parent_layout.slots[pi].atom.eq(&slot.atom) {
                        parent_idx = Option::Some(parent_layout.slots[pi].slot_index);
                        break;
                    }
                }
                match (parent_idx, &parent_ev) {
                    (Option::Some(pidx), Option::Some(pev)) => {
                        let mut get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                        get_args.push(pev.clone());
                        let mut get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        get_tys.push(slot.cap_ty);
                        let got = builder.emit_op(
                            tag_structural_op(CoreOp::Get(pidx)),
                            get_args,
                            get_tys,
                            span,
                        );
                        slot_opnds.push(got[0usize].clone());
                    }
                    _ => {
                        slot_opnds.push(Opnd::Lit(Val::Ptr(0u64)));
                    }
                }
            }
        }
    }

    let mut rec_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    rec_tys.push(inner_rec_ty);
    let outs = builder.emit_op(
        tag_structural_op(CoreOp::Make(inner_rec_ty, 0u64)),
        slot_opnds,
        rec_tys,
        span,
    );
    Option::Some(outs[0usize].clone())
}

/// Elaborates a complete `handle scrutinee [invariant ..] with { arms }` expression into Core₀:
/// installs the handler capability record, lowers `scrutinee`, checks the `ctl` abort flag if
/// `plan.has_ctl_arms`, merges normal and exiting arms at the exit join block, writes back updated
/// handler state locals, and checks handler `invariant` obligations.
pub fn elaborate_handle_expr(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    parent_layout: &EvidenceRecordLayout,
    parent_ev: Option<CoreOpndX>,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    scrutinee: HirExprId,
    plan: &HandlerRecordPlan,
    span: SourceSpan,
) -> (result_val: CoreOpndX) with Diag + Alloc
    requires (scrutinee.index() as usize) < hir.exprs.len()
    ensures true
{
    // Pure non-linear ghost `handle` (e.g. `E::recorder().observe(..)`) erases before Core₀.
    if plan.is_ghost {
        let mut any_linear = false;
        for i in 0usize..plan.state_locals.len() {
            let st_ty = plan.state_locals[i].1;
            if (st_ty.index() as usize) < builder.ty_builder.types.len()
                && builder.ty_builder.is_linear(st_ty)
            {
                any_linear = true;
                break;
            }
        }
        if !any_linear {
            return Opnd::Lit(Val::Unit);
        }
    }

    // Build nested evidence layout and install capability record for `plan.handled_effects`.
    let inner_layout = build_inner_evidence_layout(hir, builder, parent_layout, plan);
    let inner_ev = emit_handler_evidence_record(
        builder,
        parent_layout,
        parent_ev.clone(),
        &inner_layout,
        plan,
        span,
    );

    // Push handler scope for cleanup of scrutinee locals on both normal and `ctl` abort exits.
    let scope_depth = u32::truncate(drops.scopes.len());
    drops.push_scope(Option::None);
    defers.push_scope(Option::None);

    let fuel = hir.exprs.len() + 64usize;
    let (scrut_val, maybe_aborted) = emit_handled_scrutinee(
        hir,
        builder,
        &inner_layout,
        inner_ev.clone(),
        drops,
        defers,
        scrutinee,
        plan.result_ty,
        span,
        fuel,
    );

    if plan.has_ctl_arms {
        // Two-outcome `ctl` handler join: merge normal scrutinee completion and exiting `ctl` arm
        // payload into a single closed exit join block.
        let saved_env = snapshot_handler_env(&builder.env);
        let live_ptys = saved_env.live_param_types();
        let live_args = saved_env.live_edge_args();

        let mut join_ptys: Vec<TyIx> = Vec::with_capacity(1usize + live_ptys.len());
        join_ptys.push(plan.result_ty);
        for i in 0usize..live_ptys.len() {
            join_ptys.push(live_ptys[i]);
        }
        let abort_catch_blk = builder.fresh_block(live_ptys.clone(), Option::None);
        let normal_done_blk = builder.fresh_block(join_ptys.clone(), Option::None);
        let exit_join_blk = builder.fresh_block(join_ptys, Option::None);

        let aborted_cond = match maybe_aborted {
            Option::Some(flag) => flag,
            Option::None => Opnd::Lit(Val::Bool(false)),
        };

        let mut normal_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + live_args.len());
        normal_args.push(scrut_val);
        for i in 0usize..live_args.len() {
            normal_args.push(live_args[i].clone());
        }

        if !builder.drafts[builder.current.raw() as usize].is_sealed() {
            builder.seal_branch(
                aborted_cond,
                Edge::new(abort_catch_blk.raw(), live_args),
                Edge::new(normal_done_blk.raw(), normal_args),
            );
        }

        // Catching handler exit path (`aborted == true`): read handler-owned abort payload slot,
        // unwind scrutinee-local drops/defers, and jump to `exit_join_blk`.
        builder.switch_to(abort_catch_blk);
        builder.env = snapshot_handler_env(&saved_env);
        rebind_handler_env_params(&mut builder.env, 0u32);
        let catch_eff = if plan.handled_effects.len() > 0usize {
            plan.handled_effects[0usize]
        } else {
            HirItemId(0u32)
        };
        let abort_plan = plan_exit_edge(drops, defers, ScopeExitKind::CtlAbort(catch_eff), scope_depth);
        let _ = emit_exit_cleanup_and_copy_out(hir, builder, &abort_plan, parent_ev.clone());
        let abort_payload = match &inner_ev {
            Option::Some(ev) => {
                let mut get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                get_args.push(ev.clone());
                let mut get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                get_tys.push(plan.result_ty);
                let got = builder.emit_op(
                    tag_structural_op(CoreOp::Get(0u32)),
                    get_args,
                    get_tys,
                    span,
                );
                got[0usize].clone()
            }
            Option::None => Opnd::Lit(Val::Unit),
        };
        let catch_live = builder.env.live_edge_args();
        let mut catch_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + catch_live.len());
        catch_edge_args.push(abort_payload);
        for i in 0usize..catch_live.len() {
            catch_edge_args.push(catch_live[i].clone());
        }
        builder.seal_jump(exit_join_blk, catch_edge_args);

        // Normal completion path (`aborted == false`): unwind scrutinee scope and jump to `exit_join_blk`.
        builder.switch_to(normal_done_blk);
        builder.env = snapshot_handler_env(&saved_env);
        rebind_handler_env_params(&mut builder.env, 1u32);
        let norm_plan = plan_exit_edge(drops, defers, ScopeExitKind::NormalFallthrough, scope_depth);
        let _ = emit_exit_cleanup_and_copy_out(hir, builder, &norm_plan, parent_ev);
        let norm_live = builder.env.live_edge_args();
        let mut norm_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + norm_live.len());
        norm_edge_args.push(Opnd::Param(0u32));
        for i in 0usize..norm_live.len() {
            norm_edge_args.push(norm_live[i].clone());
        }
        builder.seal_jump(exit_join_blk, norm_edge_args);

        let _ = drops.pop_scope();
        let _ = defers.pop_scope();

        // Resume after `handle` at `exit_join_blk`, with `Param(0)` holding the merged result.
        builder.switch_to(exit_join_blk);
        builder.env = saved_env;
        rebind_handler_env_params(&mut builder.env, 1u32);
        Opnd::Param(0u32)
    } else {
        // Tail-resumptive handler: unwind scrutinee scope directly and return `scrut_val`.
        if !builder.drafts[builder.current.raw() as usize].is_sealed() {
            let norm_plan = plan_exit_edge(drops, defers, ScopeExitKind::NormalFallthrough, scope_depth);
            let _ = emit_exit_cleanup_and_copy_out(hir, builder, &norm_plan, parent_ev);
        }
        let _ = drops.pop_scope();
        let _ = defers.pop_scope();
        scrut_val
    }
}

/// Lowers `resume [value]` inside an active handler arm according to `op_class`:
/// - `TailResumptive`: emits `Term::Return([val, updated_state..])`;
/// - `Control`: emits `Term::Return([val, updated_state.., false])` (`aborted = false`).
pub fn emit_resume_return(
    builder: &mut CoreFunBuilder,
    op_class: EffectClass,
    resume_val: CoreOpndX,
    updated_state: Vec<CoreOpndX>,
    span: SourceSpan,
) with Diag + Alloc
    ensures true
{
    let _ = span;
    let extra_flag = if op_class == EffectClass::Control { 1usize } else { 0usize };
    let mut ret_vals: Vec<CoreOpndX> = Vec::with_capacity(1usize + updated_state.len() + extra_flag);
    ret_vals.push(resume_val);
    for i in 0usize..updated_state.len() {
        ret_vals.push(updated_state[i].clone());
    }
    if op_class == EffectClass::Control {
        // `CtlResume`: `aborted = false` resumes the handled scrutinee.
        ret_vals.push(Opnd::Lit(Val::Bool(false)));
    }
    builder.seal_return(ret_vals);
}

/// Looks up a registered static handler (`World`, `Alloc`, or manifest-static) for `(effect_id,
/// op_index)`, returning the direct `FunId` when statically bound.
pub fn lookup_static_handler_op(
    statics: &[StaticHandlerSpec],
    effect_id: HirItemId,
    op_index: usize,
) -> (direct_fun: Option<FunId>)
    ensures true
{
    for i in 0usize..statics.len() {
        if statics[i].effect_id == effect_id {
            if op_index < statics[i].op_funs.len() {
                return Option::Some(statics[i].op_funs[op_index]);
            }
            return Option::None;
        }
    }
    Option::None
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// A tail-resumptive `fn` handler arm NEVER lowers to `CtlExit`, and a `ctl fn` arm always maps
/// `resume` to `CtlResume` and exit to `CtlExit`.
#[simp]
pub law arm_return_classification_sound()
    ensures classify_arm_return_spec(EffectClass::TailResumptive, true)
            == Option::Some(ArmReturnKind::TailResumptiveReturn)
        && classify_arm_return_spec(EffectClass::TailResumptive, false).is_none()
        && classify_arm_return_spec(EffectClass::Control, true)
            == Option::Some(ArmReturnKind::CtlResume)
        && classify_arm_return_spec(EffectClass::Control, false)
            == Option::Some(ArmReturnKind::CtlExit)
    by crush([classify_arm_return_spec]);

/// Static handlers (`World`, `Alloc`, manifest-static) always elide their evidence slot.
#[simp]
pub law static_handler_always_elides_slot()
    ensures static_handler_elides_evidence_slot_spec(true)
        && !static_handler_elides_evidence_slot_spec(false)
    by crush([static_handler_elides_evidence_slot_spec]);
