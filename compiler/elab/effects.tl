//! Lexical single-evidence-pointer capability passing, `ctl` two-outcome abort returns, and `?`
//! lowering (`compiler/elab/effects.tl`).
//!
//! Compiles ALL user and library effects strictly above Core₀:
//! - **Zero `Perform` or `Handle` in Core₀:** both executable code and the proof model read the
//!   exact same Core₀ functions.
//! - **Single evidence pointer per function (Koka-style):** a function whose row carries one or
//!   more non-static capability effects takes ONE evidence pointer parameter (`TyShape::Agg` of
//!   capability slots in canonical deterministic order) — a row of five effects costs one
//!   register, not five. A function whose row contains only `div` and/or `trap` (or is empty `()`)
//!   takes **no** evidence pointer at all.
//! - **Tail-resumptive `fn` operations:** `E::op(args)` projects the operation's `Fn` slot from
//!   the evidence record (`CoreOp::Get`) and emits `Inst::CallInd` (or direct `Inst::Call` when
//!   backed by a static handler such as `World` or `Alloc`).
//! - **`ctl fn` two-outcome abort returns:** every function in a `ctl`-handled scope returns
//!   `(val: T, aborted: bool)` (with abort payload written into the handler's slot / copy-out
//!   channel). Every crossing call is followed by a single `Term::Branch(aborted, abort_blk, cont_blk)`.
//!   On `abort_blk`, intervening `defer` blocks, reverse-order `Drop::drop` calls, `&mut` copy-outs,
//!   `exits` clauses, and module-boundary `S::invariant` re-packs run before returning `aborted = true`.
//! - **`?` lowering:** lowers `TryLowerKind::EarlyReturn`
//!   to `Try::branch` + early `return Try::from_residual(r)` (running cleanup) and
//!   `TryLowerKind::PerformFail` to `Try::branch` + `Fail::fail(r)`.

use crate::closures::ClosurePlan;
use crate::core_build::{BlockEnv, BlockId, CoreFunBuilder, CoreOpndX, LocalSlot};
use crate::defer::{DeferStack, ScopeExitKind};
use crate::drops::{DropScopeStack, emit_exit_cleanup_and_copy_out, plan_exit_edge};
use crate::resolve_ops::tag_structural_op;
use compiler::front::hir::{
    BuiltinAttrKind, EffectAtom, EffectClass, HirArena, HirAttrKind, HirExprId, HirItemId,
    HirItemKind, HirRowId, TryLowerKind,
};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::dialect::{CmpRel, CoreDX, CoreOp, FunId, Radix, Sg, TrapKind, TyIx, TyShape, Val, W};
use ir::fun::{Callee, Edge, Opnd};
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
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Single-Evidence-Pointer & Two-Outcome `ctl` Specifications -------------------------------------

/// Normative predicate: whether an `EffectAtom` requires a runtime capability slot in the
/// function's single evidence record (`div` and `trap` NEVER occupy capability slots).
pub open(pub) ghost fn atom_needs_cap_slot_spec(atom: EffectAtom) -> bool {
    match atom {
        EffectAtom::Div | EffectAtom::Trap => false,
        EffectAtom::Named { .. }
        | EffectAtom::RowVar(_)
        | EffectAtom::AssocEffect { .. }
        | EffectAtom::DropOf(_) => true,
    }
}

/// Normative predicate: whether a function with effect row `atoms` takes an evidence pointer
/// parameter in Core₀ (pure, `div`-only, and `trap`-only rows take NONE).
pub open(pub) ghost fn row_needs_evidence_ptr_spec(atoms: Seq<EffectAtom>) -> bool
    decreases atoms.len()
{
    if atoms.len() == 0 {
        false
    } else {
        atom_needs_cap_slot_spec(atoms.index_at(0))
            || row_needs_evidence_ptr_spec(atoms.subrange(1, atoms.len()))
    }
}

/// Normative predicate: whether a function in a row containing `ctl` effects needs the two-outcome
/// abort-flag return convention `(val: T, aborted: bool)`.
pub open(pub) ghost fn row_needs_ctl_flag_spec(
    atoms: Seq<EffectAtom>,
    atom_has_ctl: ghost fn(EffectAtom) -> bool,
) -> bool
    decreases atoms.len()
{
    if atoms.len() == 0 {
        false
    } else {
        (atom_needs_cap_slot_spec(atoms.index_at(0)) && atom_has_ctl(atoms.index_at(0)))
            || row_needs_ctl_flag_spec(atoms.subrange(1, atoms.len()), atom_has_ctl)
    }
}

/// Normative predicate: maximum number of evidence pointer parameters added to ANY Core₀ function
/// regardless of how many effects appear in its row (`0` or `1`, NEVER `> 1`).
pub open(pub) ghost fn evidence_param_count_spec(atoms: Seq<EffectAtom>) -> Nat {
    if row_needs_evidence_ptr_spec(atoms) { 1 } else { 0 }
}

// ---- Evidence Record Layout & Two-Outcome Return Descriptors ----------------------------------------

/// One capability slot inside a function's single evidence record `TyShape::Agg`.
pub struct EvidenceSlot {
    /// Fixed deterministic field index inside the evidence `TyShape::Agg` record.
    pub slot_index: u32,
    /// Effect atom represented by this capability slot (`Named`, `RowVar`, `AssocEffect`, `DropOf`).
    pub atom: EffectAtom,
    /// Core₀ slot type of this capability record (aggregate of `Fn` op pointers + state pointer).
    pub cap_ty: TyIx,
    /// True when this capability is statically bound (e.g. `World`, `Alloc`, or manifest-static
    /// handler) so `inst` can substitute direct calls and eliminate the slot.
    pub is_static: bool,
    /// True when this effect declares at least one `ctl fn` operation.
    pub has_ctl_ops: bool,
}

impl Drop for EvidenceSlot {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EvidenceSlot { slot_index: _, atom, cap_ty: _, is_static: _, has_ctl_ops: _ } = self;
        let _ = atom;
    }
}

/// Layout of the single Koka-style evidence record passed to a Core₀ function.
pub struct EvidenceRecordLayout {
    /// Source HIR effect row summarized by this layout.
    pub hir_row: HirRowId,
    /// Core₀ aggregate type `TyShape::Agg` of the evidence record (`Option::None` when pure / `div` / `trap` only).
    pub record_ty: Option<TyIx>,
    /// Ordered capability slots (`0..slots.len()`).
    pub slots: Vec<EvidenceSlot>,
    /// True iff at least one slot has `has_ctl_ops == true`, activating `(val, aborted: bool)` returns.
    pub uses_ctl_return: bool,
}

impl Drop for EvidenceRecordLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EvidenceRecordLayout { hir_row: _, record_ty: _, slots, uses_ctl_return: _ } = self;
        let _ = slots;
    }
}

impl EvidenceRecordLayout {
    /// Number of evidence pointer parameters added to the Core₀ function signature (`0` or `1`).
    pub open(pub) fn evidence_param_count(&self) -> (n: u32)
        ensures n == 0u32 || n == 1u32
    {
        match self.record_ty {
            Option::Some(_) => 1u32,
            Option::None => 0u32,
        }
    }

    /// Finds the `EvidenceSlot` carrying concrete effect `effect_id`, if present in this row.
    pub fn find_named_effect(&self, effect_id: HirItemId) -> (slot: Option<&EvidenceSlot>)
        ensures true
    {
        for i in 0usize..self.slots.len() {
            match &self.slots[i].atom {
                EffectAtom::Named { effect_id: eid, .. } => {
                    if *eid == effect_id {
                        return Option::Some(&self.slots[i]);
                    }
                }
                _ => {}
            }
        }
        Option::None
    }
}

/// Result of lowering a `ctl`-capable call or `E::op(args)` perform site.
pub struct CtlCallResult {
    /// Normal return value operand valid on the continuation block (`aborted == false`).
    pub value: CoreOpndX,
    /// Continuation block active when the call resumed / returned normally.
    pub cont_block: BlockId,
    /// True iff a `Term::Branch(aborted, abort_blk, cont_blk)` test was emitted after the call.
    pub emitted_abort_test: bool,
}

impl Drop for CtlCallResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CtlCallResult { value, cont_block: _, emitted_abort_test: _ } = self;
        let _ = value;
    }
}

// ---- Internal Evidence & Abort-Unwind Helpers -------------------------------------------------------

/// Emits an effect-lowering diagnostic via `Diag::report`.
fn report_eff_diag(code: &str, msg: &str, span: SourceSpan) with Diag + Alloc {
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(msg),
        span: Option::Some(span),
        obligation: Option::None,
        help: Option::None,
    });
}

/// Snapshots `BlockEnv` for closed-block branch restoration.
fn snapshot_eff_env(env: &BlockEnv) -> (snap: BlockEnv) with Alloc {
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

/// Rebinds live slots in `env` to sequential `Opnd::Param(base_param..)` after entering a new block.
fn rebind_eff_env_params(env: &mut BlockEnv, base_param: u32) with Alloc {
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

/// Checks whether effect item `effect_id` is marked as a static built-in capability (`#[lang("world")]`
/// or `#[lang("alloc")]`).
fn effect_item_is_static(hir: &HirArena, effect_id: HirItemId) -> bool {
    match hir.get_item(effect_id) {
        Option::None => false,
        Option::Some(it) => {
            for i in 0usize..it.attrs.len() {
                let aid = it.attrs[i];
                if (aid.index() as usize) < hir.attrs.len() {
                    match &hir.attr(aid).kind {
                        HirAttrKind::Builtin { kind: BuiltinAttrKind::Lang, key: Option::Some(k), .. } => {
                            let ks = k.as_str();
                            if ks == "world" || ks == "alloc" {
                                return true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            false
        }
    }
}

/// Inspects an effect item's operations to determine `(op_count, has_ctl_ops)`.
fn inspect_effect_ops(hir: &HirArena, effect_id: HirItemId) -> (op_count: usize, has_ctl: bool) {
    match hir.get_item(effect_id) {
        Option::None => (0usize, false),
        Option::Some(it) => match &it.kind {
            HirItemKind::Effect { ops, .. } => {
                let mut has_ctl = false;
                for i in 0usize..ops.len() {
                    if ops[i].class == EffectClass::Control {
                        has_ctl = true;
                    }
                }
                (ops.len(), has_ctl)
            }
            _ => (0usize, false),
        },
    }
}

/// Derives the deterministic direct `FunId` for a static capability operation `(effect_id, op_index)`.
fn derive_static_op_fun_id(effect_id: HirItemId, op_index: usize) -> FunId {
    let base = ((effect_id.index() as u64) + 1u64).wrapping_mul(0x9e3779b97f4a7c15u64);
    FunId::from_raw(base ^ ((u64::truncate(op_index) + 1u64).wrapping_mul(0xbf58476d1ce4e5b9u64)))
}

/// Finds the first `ctl` effect slot in `layout` carrying `#[lang("fail")]` (or any `ctl` named effect
/// as fallback) for lowering `TryLowerKind::PerformFail`.
fn find_fail_effect_in_layout(hir: &HirArena, layout: &EvidenceRecordLayout) -> Option<HirItemId> {
    let mut fallback: Option<HirItemId> = Option::None;
    for i in 0usize..layout.slots.len() {
        match &layout.slots[i].atom {
            EffectAtom::Named { effect_id, .. } => {
                if (effect_id.index() as usize) < hir.items.len() {
                    let it = hir.item(*effect_id);
                    for a in 0usize..it.attrs.len() {
                        let aid = it.attrs[a];
                        if (aid.index() as usize) < hir.attrs.len() {
                            match &hir.attr(aid).kind {
                                HirAttrKind::Builtin {
                                    kind: BuiltinAttrKind::Lang,
                                    key: Option::Some(k),
                                    ..
                                } => {
                                    if k.as_str() == "fail" {
                                        return Option::Some(*effect_id);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if layout.slots[i].has_ctl_ops && fallback.is_none() {
                    fallback = Option::Some(*effect_id);
                }
            }
            _ => {}
        }
    }
    fallback
}

// ---- Evidence Construction, Perform & `?` Lowering Routines -----------------------------------------

/// Computes the deterministic `EvidenceRecordLayout` for HIR effect row `row_id`, omitting `div`
/// and `trap` from capability slots and detecting whether `ctl` two-outcome returns are required.
pub fn layout_evidence_record(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    row_id: HirRowId,
) -> (layout: EvidenceRecordLayout) with Diag + Alloc
    requires (row_id.index() as usize) < hir.rows.len()
    ensures layout.hir_row == row_id
        && layout.evidence_param_count() <= 1u32
{
    let row = hir.row(row_id);
    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);
    let ptr_ty = builder.ty_builder.intern_shape(TyShape::Ptr, false, Option::None);

    let mut slots: Vec<EvidenceSlot> = Vec::new();
    let mut slot_tys: Vec<TyIx> = Vec::new();
    let mut uses_ctl_return = false;

    for i in 0usize..row.atoms.len() {
        let atom = &row.atoms[i];
        match atom {
            // `div` and `trap` NEVER occupy capability slots.
            EffectAtom::Div | EffectAtom::Trap => {}
            EffectAtom::Named { effect_id, args: _ } => {
                let (op_count, has_ctl) = inspect_effect_ops(hir, *effect_id);
                let is_static = effect_item_is_static(hir, *effect_id);
                // Capability record layout: `[op_0: Fn, .., op_{n-1}: Fn, state: Ptr, (abort_slot: Ptr if ctl)]`
                let extra = if has_ctl { 2usize } else { 1usize };
                let mut cap_fields: Vec<TyIx> = Vec::with_capacity(op_count + extra);
                for _op in 0usize..op_count {
                    cap_fields.push(fn_ty);
                }
                cap_fields.push(ptr_ty);
                if has_ctl {
                    cap_fields.push(ptr_ty);
                }
                let cap_ty = builder.ty_builder.intern_shape(
                    TyShape::Agg(Radix::from_vec(cap_fields)),
                    false,
                    Option::None,
                );
                let slot_index = u32::truncate(slots.len());
                slots.push(EvidenceSlot {
                    slot_index,
                    atom: atom.clone(),
                    cap_ty,
                    is_static,
                    has_ctl_ops: has_ctl,
                });
                slot_tys.push(cap_ty);
                if has_ctl {
                    uses_ctl_return = true;
                }
            }
            EffectAtom::RowVar(_) | EffectAtom::AssocEffect { .. } | EffectAtom::DropOf(_) => {
                let slot_index = u32::truncate(slots.len());
                slots.push(EvidenceSlot {
                    slot_index,
                    atom: atom.clone(),
                    cap_ty: ptr_ty,
                    is_static: false,
                    has_ctl_ops: false,
                });
                slot_tys.push(ptr_ty);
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
        hir_row: row_id,
        record_ty,
        slots,
        uses_ctl_return,
    }
}

/// Builds a sub-row evidence record operand for calling a callee whose effect row `callee_layout`
/// is a subset of the caller's `caller_layout` (reusing `caller_ev` directly when layouts match).
pub fn adapt_evidence_for_call(
    builder: &mut CoreFunBuilder,
    caller_layout: &EvidenceRecordLayout,
    caller_ev: Option<CoreOpndX>,
    callee_layout: &EvidenceRecordLayout,
    span: SourceSpan,
) -> (callee_ev: Option<CoreOpndX>) with Diag + Alloc
    ensures callee_ev.is_some() <==> callee_layout.record_ty.is_some()
{
    let callee_rec_ty = match callee_layout.record_ty {
        Option::None => return Option::None,
        Option::Some(ty) => ty,
    };

    // Fast path: reuse caller's single evidence pointer directly when slot sequences match 1-to-1.
    if caller_layout.record_ty == Option::Some(callee_rec_ty)
        && caller_layout.slots.len() == callee_layout.slots.len()
    {
        let mut all_same = true;
        for i in 0usize..callee_layout.slots.len() {
            if !caller_layout.slots[i].atom.eq(&callee_layout.slots[i].atom) {
                all_same = false;
                break;
            }
        }
        if all_same {
            match caller_ev {
                Option::Some(ev) => return Option::Some(ev),
                Option::None => {}
            }
        }
    }

    // Sub-row projection: pack each required callee capability slot from `caller_ev`.
    let mut sub_args: Vec<CoreOpndX> = Vec::with_capacity(callee_layout.slots.len());
    for ci in 0usize..callee_layout.slots.len() {
        let target_slot = &callee_layout.slots[ci];
        let mut found_idx: Option<u32> = Option::None;
        for pi in 0usize..caller_layout.slots.len() {
            if caller_layout.slots[pi].atom.eq(&target_slot.atom) {
                found_idx = Option::Some(caller_layout.slots[pi].slot_index);
                break;
            }
        }
        match (found_idx, &caller_ev) {
            (Option::Some(src_idx), Option::Some(cev)) => {
                let mut get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                get_args.push(cev.clone());
                let mut get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                get_tys.push(target_slot.cap_ty);
                let got = builder.emit_op(
                    tag_structural_op(CoreOp::Get(src_idx)),
                    get_args,
                    get_tys,
                    span,
                );
                sub_args.push(got[0usize].clone());
            }
            _ => {
                if !target_slot.is_static {
                    report_eff_diag(
                        "missing-capability",
                        "callee requires an effect capability not present in caller's evidence record",
                        span,
                    );
                }
                sub_args.push(Opnd::Lit(Val::Ptr(0u64)));
            }
        }
    }

    let mut rec_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    rec_tys.push(callee_rec_ty);
    let outs = builder.emit_op(
        tag_structural_op(CoreOp::Make(callee_rec_ty, 0u64)),
        sub_args,
        rec_tys,
        span,
    );
    Option::Some(outs[0usize].clone())
}

/// Lowers `E::op(args)` (`HirExprKind::Perform`) strictly above Core₀:
/// - If `E` is bound to a static handler (e.g. `World`, `Alloc`), emits a direct `Inst::Call`.
/// - Otherwise projects `E`'s capability record and `op_index`'s `Fn` slot from `ev_ptr` via
///   `CoreOp::Get` and emits `Inst::CallInd`.
/// - If `op_class == EffectClass::Control`, appends the single `Term::Branch(aborted, ..)` test
///   whose abort branch runs `drops` + `defers` + `&mut` copy-out + `exits` checks.
pub fn emit_effect_perform(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    layout: &EvidenceRecordLayout,
    ev_ptr: Option<CoreOpndX>,
    drops: &DropScopeStack,
    defers: &DeferStack,
    effect_id: HirItemId,
    op_index: usize,
    op_class: EffectClass,
    args: Vec<CoreOpndX>,
    ret_ty: TyIx,
    span: SourceSpan,
) -> (res: CtlCallResult) with Diag + Alloc
    requires (effect_id.index() as usize) < hir.items.len()
    ensures (op_class == EffectClass::Control) ==> res.emitted_abort_test
{
    let bool_ty = builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None);
    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);
    let ptr_ty = builder.ty_builder.intern_shape(TyShape::Ptr, false, Option::None);

    let mut res_tys: Vec<TyIx> = Vec::with_capacity(if op_class == EffectClass::Control { 2usize } else { 1usize });
    res_tys.push(ret_ty);
    if op_class == EffectClass::Control {
        res_tys.push(bool_ty);
    }

    let (op_count, _) = inspect_effect_ops(hir, effect_id);
    let outs = match (layout.find_named_effect(effect_id), &ev_ptr) {
        (Option::Some(slot), _) if slot.is_static => {
            // Static capability (`World`, `Alloc`, or manifest-static): emit direct `Inst::Call`.
            let direct_fid = derive_static_op_fun_id(effect_id, op_index);
            builder.emit_call(Callee::Direct(direct_fid), args, res_tys, span)
        }
        (Option::Some(slot), Option::Some(ev)) => {
            // Dynamic capability: project `E`'s capability record from the single evidence pointer.
            let mut ev_get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            ev_get_args.push(ev.clone());
            let mut ev_get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            ev_get_tys.push(slot.cap_ty);
            let cap_outs = builder.emit_op(
                tag_structural_op(CoreOp::Get(slot.slot_index)),
                ev_get_args,
                ev_get_tys,
                span,
            );
            let cap_rec = cap_outs[0usize].clone();

            // Project operation `Fn` pointer at `op_index` and handler state pointer at `op_count`.
            let mut fn_get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            fn_get_args.push(cap_rec.clone());
            let mut fn_get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            fn_get_tys.push(fn_ty);
            let fn_outs = builder.emit_op(
                tag_structural_op(CoreOp::Get(u32::truncate(op_index))),
                fn_get_args,
                fn_get_tys,
                span,
            );

            let mut st_get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            st_get_args.push(cap_rec);
            let mut st_get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            st_get_tys.push(ptr_ty);
            let st_outs = builder.emit_op(
                tag_structural_op(CoreOp::Get(u32::truncate(op_count))),
                st_get_args,
                st_get_tys,
                span,
            );

            let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + args.len());
            call_args.push(st_outs[0usize].clone());
            for i in 0usize..args.len() {
                call_args.push(args[i].clone());
            }
            builder.emit_call_ind(fn_outs[0usize].clone(), call_args, res_tys, span)
        }
        _ => {
            if !effect_item_is_static(hir, effect_id) {
                report_eff_diag(
                    "missing-evidence-ptr",
                    "effect operation performed without a matching capability slot in evidence record",
                    span,
                );
            }
            let direct_fid = derive_static_op_fun_id(effect_id, op_index);
            builder.emit_call(Callee::Direct(direct_fid), args, res_tys, span)
        }
    };

    if op_class == EffectClass::Control {
        let normal_val = outs[0usize].clone();
        let aborted_flag = outs[1usize].clone();
        emit_ctl_abort_check(
            hir,
            builder,
            drops,
            defers,
            normal_val,
            aborted_flag,
            effect_id,
            ev_ptr,
            span,
        )
    } else {
        CtlCallResult {
            value: outs[0usize].clone(),
            cont_block: builder.current,
            emitted_abort_test: false,
        }
    }
}

/// Appends the post-call `ctl` abort test `Term::Branch(aborted_flag, abort_cleanup_blk, cont_blk)`
/// after any call crossing functions inside a `ctl`-capable scope, unwinding `drops` + `defers` +
/// `&mut` copy-out on `abort_cleanup_blk` before returning `(dummy_val, copy_outs.., true)`.
pub fn emit_ctl_abort_check(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    drops: &DropScopeStack,
    defers: &DeferStack,
    normal_val: CoreOpndX,
    aborted_flag: CoreOpndX,
    abort_effect: HirItemId,
    ev_ptr: Option<CoreOpndX>,
    span: SourceSpan,
) -> (res: CtlCallResult) with Diag + Alloc
    ensures res.emitted_abort_test
{
    let _ = span;
    let saved_env = snapshot_eff_env(&builder.env);
    let live_ptys = saved_env.live_param_types();
    let live_args = saved_env.live_edge_args();

    let val_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let abort_blk = builder.fresh_block(live_ptys.clone(), Option::None);
    let mut cont_ptys: Vec<TyIx> = Vec::with_capacity(1usize + live_ptys.len());
    cont_ptys.push(val_ty);
    for i in 0usize..live_ptys.len() {
        cont_ptys.push(live_ptys[i]);
    }
    let cont_blk = builder.fresh_block(cont_ptys, Option::None);

    let mut cont_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + live_args.len());
    cont_args.push(normal_val);
    for i in 0usize..live_args.len() {
        cont_args.push(live_args[i].clone());
    }

    // Single `Term::Branch(aborted_flag, abort_cleanup_blk, cont_blk)` test per crossing call.
    builder.seal_branch(
        aborted_flag,
        Edge::new(abort_blk.raw(), live_args),
        Edge::new(cont_blk.raw(), cont_args),
    );

    // Emit abort unwind edge: intervening `defer`s, reverse-order drops, `&mut` copy-outs, and
    // `aborted = true` return.
    builder.switch_to(abort_blk);
    builder.env = snapshot_eff_env(&saved_env);
    rebind_eff_env_params(&mut builder.env, 0u32);
    let plan = plan_exit_edge(drops, defers, ScopeExitKind::CtlAbort(abort_effect), 0u32);
    let copy_outs = emit_exit_cleanup_and_copy_out(hir, builder, &plan, ev_ptr);
    let mut abort_rets: Vec<CoreOpndX> = Vec::with_capacity(2usize + copy_outs.len());
    abort_rets.push(Opnd::Lit(Val::Unit));
    for i in 0usize..copy_outs.len() {
        abort_rets.push(copy_outs[i].clone());
    }
    abort_rets.push(Opnd::Lit(Val::Bool(true)));
    builder.seal_return(abort_rets);

    // Resume normal execution on `cont_blk` with `Param(0)` carrying `normal_val`.
    builder.switch_to(cont_blk);
    builder.env = saved_env;
    rebind_eff_env_params(&mut builder.env, 1u32);
    CtlCallResult {
        value: Opnd::Param(0u32),
        cont_block: cont_blk,
        emitted_abort_test: true,
    }
}

/// Lowers postfix `e?` (`HirExprKind::TryOp`) according to `lower: TryLowerKind`:
/// - `TryLowerKind::EarlyReturn`: `Try::branch(e)` -> `Continue(v)` continues, `Break(r)` runs
///   scope cleanup (`drops`/`defers`/`&mut` copy-out) and returns `Try::from_residual(r)`.
/// - `TryLowerKind::PerformFail`: `Try::branch(e)` -> `Continue(v)` continues, `Break(r)` lowers
///   to `emit_effect_perform` for `Fail::fail(r)`.
pub fn emit_try_op(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    layout: &EvidenceRecordLayout,
    ev_ptr: Option<CoreOpndX>,
    drops: &DropScopeStack,
    defers: &DeferStack,
    scrutinee: CoreOpndX,
    lower: TryLowerKind,
    ok_ty: TyIx,
    span: SourceSpan,
) -> (val: CoreOpndX) with Diag + Alloc
    ensures true
{
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let bool_ty = builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None);

    // Inspect discriminant tag of `Try::branch(scrutinee)`: tag `0` => `Continue(v)`, `!= 0` => `Break(r)`.
    let mut tag_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
    tag_args.push(scrutinee.clone());
    let mut tag_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    tag_tys.push(word64_ty);
    let tag_outs = builder.emit_op(tag_structural_op(CoreOp::Tag), tag_args, tag_tys, span);

    let mut cmp_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
    cmp_args.push(tag_outs[0usize].clone());
    cmp_args.push(Opnd::Lit(Val::Word(W::W64, 0u64)));
    let mut cmp_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    cmp_tys.push(bool_ty);
    let is_continue = builder.emit_op(
        tag_structural_op(CoreOp::Cmp(CmpRel::Eq, Sg::U, W::W64)),
        cmp_args,
        cmp_tys,
        span,
    );

    let saved_env = snapshot_eff_env(&builder.env);
    let live_ptys = saved_env.live_param_types();
    let live_args = saved_env.live_edge_args();

    // Pre-allocate `cont_blk` (`Continue(v)`) and `break_blk` (`Break(r)`).
    let mut cont_ptys: Vec<TyIx> = Vec::with_capacity(1usize + live_ptys.len());
    cont_ptys.push(ok_ty);
    for i in 0usize..live_ptys.len() {
        cont_ptys.push(live_ptys[i]);
    }
    let mut break_ptys: Vec<TyIx> = Vec::with_capacity(1usize + live_ptys.len());
    break_ptys.push(word64_ty);
    for i in 0usize..live_ptys.len() {
        break_ptys.push(live_ptys[i]);
    }
    let cont_blk = builder.fresh_block(cont_ptys, Option::None);
    let break_blk = builder.fresh_block(break_ptys, Option::None);

    // Extract payload operand from `scrutinee` before branching so both edges stay closed.
    let mut ok_get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
    ok_get_args.push(scrutinee.clone());
    let mut ok_get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    ok_get_tys.push(ok_ty);
    let ok_val = builder.emit_op(tag_structural_op(CoreOp::Get(0u32)), ok_get_args, ok_get_tys, span);

    let mut res_get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
    res_get_args.push(scrutinee);
    let mut res_get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    res_get_tys.push(word64_ty);
    let res_val = builder.emit_op(tag_structural_op(CoreOp::Get(0u32)), res_get_args, res_get_tys, span);

    let mut cont_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + live_args.len());
    cont_edge_args.push(ok_val[0usize].clone());
    for i in 0usize..live_args.len() {
        cont_edge_args.push(live_args[i].clone());
    }
    let mut break_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + live_args.len());
    break_edge_args.push(res_val[0usize].clone());
    for i in 0usize..live_args.len() {
        break_edge_args.push(live_args[i].clone());
    }

    builder.seal_branch(
        is_continue[0usize].clone(),
        Edge::new(cont_blk.raw(), cont_edge_args),
        Edge::new(break_blk.raw(), break_edge_args),
    );

    // Lower `Break(r)` branch according to `TryLowerKind`.
    builder.switch_to(break_blk);
    builder.env = snapshot_eff_env(&saved_env);
    rebind_eff_env_params(&mut builder.env, 1u32);
    let residual_opnd = Opnd::Param(0u32);

    match lower {
        TryLowerKind::EarlyReturn { residual_ty: _ } => {
            let plan = plan_exit_edge(drops, defers, ScopeExitKind::Return, 0u32);
            let copy_outs = emit_exit_cleanup_and_copy_out(hir, builder, &plan, ev_ptr);

            // Construct `Try::from_residual(r)` (`Err(r)` / `None` variant tag `1`).
            let mut agg_fields: Vec<TyIx> = Vec::with_capacity(1usize);
            agg_fields.push(word64_ty);
            let res_agg_ty = builder.ty_builder.intern_shape(
                TyShape::Agg(Radix::from_vec(agg_fields)),
                false,
                Option::None,
            );
            let mut mk_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            mk_args.push(residual_opnd);
            let mut mk_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            mk_tys.push(res_agg_ty);
            let wrapped = builder.emit_op(
                tag_structural_op(CoreOp::Make(res_agg_ty, 1u64)),
                mk_args,
                mk_tys,
                span,
            );

            let extra_ctl = if layout.uses_ctl_return { 1usize } else { 0usize };
            let mut ret_vals: Vec<CoreOpndX> = Vec::with_capacity(1usize + copy_outs.len() + extra_ctl);
            ret_vals.push(wrapped[0usize].clone());
            for i in 0usize..copy_outs.len() {
                ret_vals.push(copy_outs[i].clone());
            }
            if layout.uses_ctl_return {
                // Early return is a normal function return (not a `ctl` abort).
                ret_vals.push(Opnd::Lit(Val::Bool(false)));
            }
            builder.seal_return(ret_vals);
        }
        TryLowerKind::PerformFail { residual_ty: _ } => {
            match find_fail_effect_in_layout(hir, layout) {
                Option::Some(fail_eff) if (fail_eff.index() as usize) < hir.items.len() => {
                    let mut fail_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                    fail_args.push(residual_opnd);
                    let _ = emit_effect_perform(
                        hir,
                        builder,
                        layout,
                        ev_ptr,
                        drops,
                        defers,
                        fail_eff,
                        0usize,
                        EffectClass::Control,
                        fail_args,
                        ok_ty,
                        span,
                    );
                    if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                        builder.seal_trap(TrapKind::Unreachable);
                    }
                }
                _ => {
                    report_eff_diag(
                        "try-missing-fail-effect",
                        "`?` requires `Fail` capability in the enclosing effect row",
                        span,
                    );
                    builder.seal_trap(TrapKind::Unreachable);
                }
            }
        }
        TryLowerKind::Error => {
            report_eff_diag("try-lower-error", "invalid `?` operator site", span);
            builder.seal_trap(TrapKind::Unreachable);
        }
    }

    // Resume normal execution on `cont_blk` with `Opnd::Param(0)` holding unwrapped `v`.
    builder.switch_to(cont_blk);
    builder.env = saved_env;
    rebind_eff_env_params(&mut builder.env, 1u32);
    Opnd::Param(0u32)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Pure, `div`-only, and `trap`-only functions NEVER take an evidence pointer parameter.
#[simp]
pub law partiality_atoms_take_no_evidence_slot()
    ensures !atom_needs_cap_slot_spec(EffectAtom::Div)
        && !atom_needs_cap_slot_spec(EffectAtom::Trap)
        && evidence_param_count_spec(Seq::empty()) == 0
    by crush([atom_needs_cap_slot_spec, row_needs_evidence_ptr_spec, evidence_param_count_spec, Seq::empty]);

/// Regardless of how many effects appear in a row, at most ONE evidence pointer parameter is
/// passed to any Core₀ function.
pub law evidence_param_count_at_most_one(atoms: Seq<EffectAtom>)
    ensures evidence_param_count_spec(atoms) <= 1
    by crush([evidence_param_count_spec]);

/// Any row requiring a `ctl` abort flag necessarily requires an evidence pointer parameter.
pub law ctl_flag_implies_evidence_ptr(
    atoms: Seq<EffectAtom>,
    atom_has_ctl: ghost fn(EffectAtom) -> bool,
)
    requires row_needs_ctl_flag_spec(atoms, atom_has_ctl)
    ensures row_needs_evidence_ptr_spec(atoms)
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush([row_needs_ctl_flag_spec])
    } else if atom_needs_cap_slot_spec(atoms.index_at(0)) && atom_has_ctl(atoms.index_at(0)) {
        by crush([row_needs_evidence_ptr_spec])
    } else {
        ctl_flag_implies_evidence_ptr(atoms.subrange(1, atoms.len()), atom_has_ctl);
        by crush([row_needs_ctl_flag_spec, row_needs_evidence_ptr_spec])
    }
}
