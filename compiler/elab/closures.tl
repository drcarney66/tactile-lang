//! Unboxed closure record conversion and trait dictionary passing (`compiler/elab/closures.tl`).
//!
//! Implements generic Core₀'s closure and dictionary representation:
//! - **Unboxed closures:** every closure literal `|x| -> R with E requires P ensures Q exits X { b }`
//!   lowers to:
//!   1. an unboxed Core₀ aggregate environment `TyShape::Agg(capture_tys)` constructed with
//!      `CoreOp::Make(env_ty, 0)` (zero heap allocation, zero `dyn`), and
//!   2. a lifted Core₀ function `FunId` taking `(env, params.., [ev_ptr])` and returning
//!      `(ret, [updated_mut_captures..], [ctl_flag])`, carrying the closure's `FnOnce`/`FnMut`/`Fn`
//!      contract (`requires`, `ensures`, `exits`).
//! - **First-class vs second-class closures:** closures capturing `&mut`
//!   (by borrow or `move`) or a non-static capability are second-class and copy updated `&mut`
//!   captures out on both normal returns and `ctl` abort exits; first-class closures hold
//!   only owned/shared values and static capabilities.
//! - **Trait dictionaries:** each trait bound on a generic function lowers to
//!   a dictionary `TyShape::Agg` record whose slots are `CoreOp::FnRef` method pointers, the
//!   type's drop glue (`T::Drop`), and a `NoTokens` (`Copy`) certificate flag when `T: Copy`
//!   (letting `pcb::blk::wf` treat `TyShape::Param(i)` as non-linear when certified). `inst`
//!   substitutes and inlines concrete dictionaries at monomorphization.

use crate::core_build::{BlockEnv, CoreFunBuilder, CoreOpndX, lower_hir_clause, lower_hir_row};
use crate::drops::DropGlueDispatch;
use crate::resolve_ops::tag_structural_op;
use compiler::front::borrow::{ClosureClass, classify_closure};
use compiler::front::hir::{
    ClauseKind, EffectAtom, HirArena, HirBodyId, HirClauseId, HirExprId, HirExprKind,
    HirGenericId, HirItemId, HirLocalId, HirRowId, HirStmtKind, HirTyId, HirUnOp,
};
use door::types::SourceSpan;
use ir::dialect::{CoreOp, FunId, Radix, TyIx, TyShape, Val};
use ir::fun::{Callee, Contract, Opnd};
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

// ---- Closure Capture Modes & Unboxed Representation Specifications ----------------------------------

/// How one free local variable is captured in an unboxed closure environment record.
pub enum CaptureKind {
    /// Captured by move (consumed into `Agg` environment; used once in `FnOnce`).
    ByMove,
    /// Captured by frozen shared borrow `&T` (stored directly in `Agg` environment).
    BySharedRef,
    /// Captured by second-class `&mut T` (copied into `Agg` on call entry, copied out on normal
    /// return and `ctl` abort exit).
    ByMutRef,
    /// Captured non-static effect capability slot from the enclosing evidence record.
    ByCapability,
}

impl Copy for CaptureKind {
    open(pub) fn copy(&self) -> (r: CaptureKind)
        ensures r == *self
    {
        match self {
            CaptureKind::ByMove => CaptureKind::ByMove,
            CaptureKind::BySharedRef => CaptureKind::BySharedRef,
            CaptureKind::ByMutRef => CaptureKind::ByMutRef,
            CaptureKind::ByCapability => CaptureKind::ByCapability,
        }
    }
}

impl Clone for CaptureKind {
    open(pub) fn clone(&self) -> (c: CaptureKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CaptureKind {
    open(pub) fn eq(&self, other: &CaptureKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CaptureKind::ByMove, CaptureKind::ByMove)
            | (CaptureKind::BySharedRef, CaptureKind::BySharedRef)
            | (CaptureKind::ByMutRef, CaptureKind::ByMutRef)
            | (CaptureKind::ByCapability, CaptureKind::ByCapability) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CaptureKind::eq]);
}

/// Which `Fn*` calling convention (`lang/fnops.tl`) a lowered closure implements.
pub enum FnTraitKind {
    /// Consumes environment by value (`FnOnce`).
    FnOnce,
    /// Copies environment in and out to thread `&mut` captures (`FnMut`).
    FnMut,
    /// Borrows environment immutably (`Fn`).
    Fn,
}

impl Copy for FnTraitKind {
    open(pub) fn copy(&self) -> (r: FnTraitKind)
        ensures r == *self
    {
        match self {
            FnTraitKind::FnOnce => FnTraitKind::FnOnce,
            FnTraitKind::FnMut => FnTraitKind::FnMut,
            FnTraitKind::Fn => FnTraitKind::Fn,
        }
    }
}

impl Clone for FnTraitKind {
    open(pub) fn clone(&self) -> (c: FnTraitKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// Normative predicate: whether a closure with capture sequence `captures` must remain
/// second-class (cannot escape its defining scope).
pub open(pub) ghost fn captures_require_second_class_spec(captures: Seq<CaptureKind>) -> bool
    decreases captures.len()
{
    if captures.len() == 0 {
        false
    } else {
        (captures.index_at(0) == CaptureKind::ByMutRef
            || captures.index_at(0) == CaptureKind::ByCapability)
            || captures_require_second_class_spec(captures.subrange(1, captures.len()))
    }
}

/// Normative predicate: whether a closure with `captures` requires copy-out slots for `&mut`
/// captures on normal return and `ctl` abort exits.
pub open(pub) ghost fn closure_needs_mut_copy_out_spec(captures: Seq<CaptureKind>) -> bool
    decreases captures.len()
{
    if captures.len() == 0 {
        false
    } else {
        (captures.index_at(0) == CaptureKind::ByMutRef)
            || closure_needs_mut_copy_out_spec(captures.subrange(1, captures.len()))
    }
}

/// Single captured field inside an unboxed closure environment `TyShape::Agg`.
pub struct ClosureCapture {
    /// Captured HIR local variable from the enclosing function.
    pub hir_local: HirLocalId,
    /// Capture mode (`ByMove`, `BySharedRef`, `ByMutRef`, `ByCapability`).
    pub kind: CaptureKind,
    /// Field index within the unboxed environment `TyShape::Agg`.
    pub field_index: u32,
    /// Core₀ slot type of this capture field.
    pub ty: TyIx,
    /// True if this capture carries a linear permission token (`FunSpec.linear`).
    pub is_linear: bool,
}

impl Copy for ClosureCapture {
    open(pub) fn copy(&self) -> (r: ClosureCapture)
        ensures r == *self
    {
        ClosureCapture {
            hir_local: self.hir_local,
            kind: self.kind,
            field_index: self.field_index,
            ty: self.ty,
            is_linear: self.is_linear,
        }
    }
}

impl Clone for ClosureCapture {
    open(pub) fn clone(&self) -> (c: ClosureCapture)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete unboxed Core₀ lowering plan for one closure literal.
pub struct ClosurePlan {
    /// Source closure body handle in `HirArena.bodies`.
    pub hir_body: HirBodyId,
    /// Lifted Core₀ `FunId` implementing the closure body.
    pub lifted_fun: FunId,
    /// Unboxed `TyShape::Agg` slot type of the capture environment (`TyShape::Unit` if captureless).
    pub env_ty: TyIx,
    /// Ordered capture fields packed into `env_ty`.
    pub captures: Vec<ClosureCapture>,
    /// Derived `FnOnce` / `FnMut` / `Fn` calling convention.
    pub fn_kind: FnTraitKind,
    /// First-class vs second-class classification (`compiler/front/borrow.tl`).
    pub closure_class: ClosureClass,
    /// Closure contract (`requires`, `ensures`, `exits`, `rows`) preserved on `lifted_fun`.
    pub contract: Contract,
}

impl Drop for ClosurePlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ClosurePlan {
            hir_body: _,
            lifted_fun: _,
            env_ty: _,
            captures,
            fn_kind: _,
            closure_class: _,
            contract,
        } = self;
        let _ = (captures, contract);
    }
}

// ---- Trait Dictionary Record Layout -----------------------------------------------------------------

/// One slot inside a generic trait dictionary `TyShape::Agg` record.
pub enum DictSlotKind {
    /// Trait method function pointer (`TyShape::Fn`, populated via `CoreOp::FnRef`).
    Method(HirItemId),
    /// Associated drop glue function pointer (`T::Drop`).
    DropGlue,
    /// Associated `Copy::copy` function pointer.
    CopyGlue,
    /// Parent supertrait dictionary sub-record (`TyShape::Agg`).
    SuperDict(HirItemId),
}

impl Copy for DictSlotKind {
    open(pub) fn copy(&self) -> (r: DictSlotKind)
        ensures r == *self
    {
        match self {
            DictSlotKind::Method(m) => DictSlotKind::Method(*m),
            DictSlotKind::DropGlue => DictSlotKind::DropGlue,
            DictSlotKind::CopyGlue => DictSlotKind::CopyGlue,
            DictSlotKind::SuperDict(t) => DictSlotKind::SuperDict(*t),
        }
    }
}

impl Clone for DictSlotKind {
    open(pub) fn clone(&self) -> (c: DictSlotKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// Core₀ `TyShape::Agg` layout for a trait dictionary passed as an explicit parameter in generic Core₀.
pub struct DictLayout {
    /// Generic type parameter `T` constrained by `trait_item`.
    pub generic_param: HirGenericId,
    /// Resolved trait item (`Copy`, `Ord`, `IndexMut`, user trait, `#[dict]` trait, etc.).
    pub trait_item: HirItemId,
    /// Core₀ aggregate type `TyShape::Agg` representing this dictionary record.
    pub dict_ty: TyIx,
    /// Ordered slots within `dict_ty`.
    pub slots: Vec<(u32, DictSlotKind, TyIx)>,
    /// True when the dictionary carries a `NoTokens` (`Copy`) certificate so `pcb::blk::wf`
    /// treats `TyShape::Param` slots of this type parameter as non-linear.
    pub certifies_no_tokens: bool,
}

impl Drop for DictLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DictLayout {
            generic_param: _,
            trait_item: _,
            dict_ty: _,
            slots,
            certifies_no_tokens: _,
        } = self;
        let _ = slots;
    }
}

/// Ghost predicate: `dict` certifies `NoTokens` (non-linearity of its type parameter) iff its
/// `certifies_no_tokens` flag is set (derived from `T: Copy`).
pub open(pub) ghost fn dict_certifies_nonlinear_spec(dict: &DictLayout) -> bool {
    dict.certifies_no_tokens
}

// ---- Internal Capture Analysis & Lifting Helpers ----------------------------------------------------

/// Checks whether `local` appears in the slice `locals`.
fn contains_local(locals: &[HirLocalId], local: HirLocalId) -> bool {
    for i in 0usize..locals.len() {
        if locals[i] == local {
            return true;
        }
    }
    false
}

/// Records free-variable reference `(local, is_mut_use)` into `found` (upgrading `is_mut_use` if
/// already present).
fn record_free_local(
    found: &mut Vec<(HirLocalId, bool)>,
    bound_params: &[HirLocalId],
    outer_env: &BlockEnv,
    local: HirLocalId,
    is_mut_use: bool,
) with Alloc {
    if contains_local(bound_params, local) {
        return;
    }
    if outer_env.lookup(local).is_none() {
        return;
    }
    for i in 0usize..found.len() {
        if found[i].0 == local {
            if is_mut_use && !found[i].1 {
                found.update(i, |entry| {
                    entry.1 = true;
                });
            }
            return;
        }
    }
    found.push((local, is_mut_use));
}

/// Extracts the root local of an assignment or `&mut` place expression, if any.
fn place_root_local(hir: &HirArena, expr_id: HirExprId, fuel: usize) -> Option<HirLocalId>
    decreases fuel
{
    if fuel == 0usize {
        return Option::None;
    }
    match hir.get_expr(expr_id) {
        Option::None => Option::None,
        Option::Some(e) => match &e.kind {
            HirExprKind::Local(lid) => Option::Some(*lid),
            HirExprKind::Field { base, .. }
            | HirExprKind::Index { base, .. }
            | HirExprKind::Slice { base, .. }
            | HirExprKind::Unary { op: HirUnOp::Deref, operand: base, .. } => {
                place_root_local(hir, *base, fuel - 1usize)
            }
            _ => Option::None,
        },
    }
}

/// Recursively collects free variables referenced inside `expr_id`, tracking whether each capture
/// is mutated (assigned or `&mut`-borrowed) so `ByMutRef` and second-class status are exact.
fn collect_free_locals_expr(
    hir: &HirArena,
    expr_id: HirExprId,
    bound_params: &[HirLocalId],
    outer_env: &BlockEnv,
    found: &mut Vec<(HirLocalId, bool)>,
    fuel: usize,
) with Alloc
    decreases fuel
{
    if fuel == 0usize {
        return;
    }
    let expr = match hir.get_expr(expr_id) {
        Option::Some(e) => e,
        Option::None => return,
    };
    match &expr.kind {
        HirExprKind::Local(lid) | HirExprKind::Old(lid) => {
            record_free_local(found, bound_params, outer_env, *lid, false);
        }
        HirExprKind::Unary { op, operand, .. } => {
            if *op == HirUnOp::MutRef {
                match place_root_local(hir, *operand, 16usize) {
                    Option::Some(root) => {
                        record_free_local(found, bound_params, outer_env, root, true);
                    }
                    Option::None => {}
                }
            }
            collect_free_locals_expr(hir, *operand, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::Binary { lhs, rhs, .. } => {
            collect_free_locals_expr(hir, *lhs, bound_params, outer_env, found, fuel - 1usize);
            collect_free_locals_expr(hir, *rhs, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::Assign { lhs, rhs, .. } => {
            match place_root_local(hir, *lhs, 16usize) {
                Option::Some(root) => {
                    record_free_local(found, bound_params, outer_env, root, true);
                }
                Option::None => {}
            }
            collect_free_locals_expr(hir, *lhs, bound_params, outer_env, found, fuel - 1usize);
            collect_free_locals_expr(hir, *rhs, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::Call { args, .. } | HirExprKind::Perform { args, .. } => {
            for i in 0usize..args.len() {
                collect_free_locals_expr(hir, args[i].0, bound_params, outer_env, found, fuel - 1usize);
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            collect_free_locals_expr(hir, *callee_expr, bound_params, outer_env, found, fuel - 1usize);
            for i in 0usize..args.len() {
                collect_free_locals_expr(hir, args[i].0, bound_params, outer_env, found, fuel - 1usize);
            }
        }
        HirExprKind::TryOp { expr: inner, .. }
        | HirExprKind::Cast { expr: inner, .. }
        | HirExprKind::Narrow { expr: inner, .. }
        | HirExprKind::Field { base: inner, .. }
        | HirExprKind::GhostBlock(inner) => {
            collect_free_locals_expr(hir, *inner, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::Index { base, index } => {
            collect_free_locals_expr(hir, *base, bound_params, outer_env, found, fuel - 1usize);
            collect_free_locals_expr(hir, *index, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::Slice { base, lo, hi, .. } => {
            collect_free_locals_expr(hir, *base, bound_params, outer_env, found, fuel - 1usize);
            match *lo {
                Option::Some(e) => collect_free_locals_expr(hir, e, bound_params, outer_env, found, fuel - 1usize),
                Option::None => {}
            }
            match *hi {
                Option::Some(e) => collect_free_locals_expr(hir, e, bound_params, outer_env, found, fuel - 1usize),
                Option::None => {}
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for i in 0usize..fields.len() {
                collect_free_locals_expr(hir, fields[i].1, bound_params, outer_env, found, fuel - 1usize);
            }
        }
        HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => {
            for i in 0usize..es.len() {
                collect_free_locals_expr(hir, es[i], bound_params, outer_env, found, fuel - 1usize);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for i in 0usize..stmts.len() {
                match hir.get_stmt(stmts[i]) {
                    Option::Some(st) => match &st.kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            collect_free_locals_expr(hir, *init, bound_params, outer_env, found, fuel - 1usize);
                            match *else_block {
                                Option::Some(eb) => {
                                    collect_free_locals_expr(hir, eb, bound_params, outer_env, found, fuel - 1usize);
                                }
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::Defer(e)
                        | HirStmtKind::GhostStmt(e) => {
                            collect_free_locals_expr(hir, *e, bound_params, outer_env, found, fuel - 1usize);
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            collect_free_locals_expr(hir, *prop, bound_params, outer_env, found, fuel - 1usize);
                        }
                        HirStmtKind::LocalItem(_) => {}
                    },
                    Option::None => {}
                }
            }
            match *tail {
                Option::Some(t) => collect_free_locals_expr(hir, t, bound_params, outer_env, found, fuel - 1usize),
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            collect_free_locals_expr(hir, *cond, bound_params, outer_env, found, fuel - 1usize);
            collect_free_locals_expr(hir, *then_branch, bound_params, outer_env, found, fuel - 1usize);
            match *else_branch {
                Option::Some(eb) => collect_free_locals_expr(hir, eb, bound_params, outer_env, found, fuel - 1usize),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_free_locals_expr(hir, *scrutinee, bound_params, outer_env, found, fuel - 1usize);
            for i in 0usize..arms.len() {
                match arms[i].guard {
                    Option::Some(g) => collect_free_locals_expr(hir, g, bound_params, outer_env, found, fuel - 1usize),
                    Option::None => {}
                }
                collect_free_locals_expr(hir, arms[i].body, bound_params, outer_env, found, fuel - 1usize);
            }
        }
        HirExprKind::Loop { body, .. } => {
            collect_free_locals_expr(hir, *body, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::While { cond, body, .. } => {
            collect_free_locals_expr(hir, *cond, bound_params, outer_env, found, fuel - 1usize);
            collect_free_locals_expr(hir, *body, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::For { iter_expr, body, .. } => {
            collect_free_locals_expr(hir, *iter_expr, bound_params, outer_env, found, fuel - 1usize);
            collect_free_locals_expr(hir, *body, bound_params, outer_env, found, fuel - 1usize);
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            collect_free_locals_expr(hir, *scrutinee, bound_params, outer_env, found, fuel - 1usize);
            for i in 0usize..arms.len() {
                collect_free_locals_expr(hir, arms[i].body, bound_params, outer_env, found, fuel - 1usize);
            }
        }
        HirExprKind::Return { value }
        | HirExprKind::Break { value, .. }
        | HirExprKind::Resume { value } => match *value {
            Option::Some(v) => collect_free_locals_expr(hir, v, bound_params, outer_env, found, fuel - 1usize),
            Option::None => {}
        },
        HirExprKind::Closure { body, .. } => match hir.get_body(*body) {
            Option::Some(nested) => {
                collect_free_locals_expr(hir, nested.root, bound_params, outer_env, found, fuel - 1usize);
            }
            Option::None => {}
        },
        _ => {}
    }
}

/// Checks whether an HIR effect row holds any non-static capability (requiring second-class
/// closure classification).
fn row_has_non_static_cap(hir: &HirArena, row: HirRowId) -> bool {
    match hir.get_row(row) {
        Option::None => false,
        Option::Some(r) => {
            for i in 0usize..r.atoms.len() {
                match &r.atoms[i] {
                    EffectAtom::Div | EffectAtom::Trap => {}
                    EffectAtom::Named { .. }
                    | EffectAtom::RowVar(_)
                    | EffectAtom::AssocEffect { .. }
                    | EffectAtom::DropOf(_) => return true,
                }
            }
            false
        }
    }
}

/// Derives a deterministic lifted `FunId` from the enclosing function ID and closure body ID.
fn derive_lifted_closure_fun_id(enclosing: FunId, body_id: HirBodyId) -> FunId {
    let mixed = (enclosing.raw() ^ 0x9e3779b97f4a7c15u64)
        .wrapping_mul(0xbf58476d1ce4e5b9u64)
        .wrapping_add((body_id.index() as u64) + 1u64);
    FunId::from_raw(mixed)
}

// ---- Closure & Dictionary Lowering Routines ---------------------------------------------------------

/// Analyzes a closure literal and produces its unboxed `ClosurePlan` (environment `Agg` layout,
/// capture modes, lifted `FunId`, and preserved contract clauses).
pub fn plan_closure_lowering(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    body_id: HirBodyId,
    is_move: bool,
    row: HirRowId,
    clauses: &[HirClauseId],
    span: SourceSpan,
) -> (plan: ClosurePlan) with Diag + Alloc
    requires (body_id.index() as usize) < hir.bodies.len()
    ensures plan.hir_body == body_id
{
    let _ = span;
    let body = hir.body(body_id);
    let mut free_locals: Vec<(HirLocalId, bool)> = Vec::new();
    let fuel = hir.exprs.len() + 64usize;
    collect_free_locals_expr(
        hir,
        body.root,
        body.params.as_slice(),
        &builder.env,
        &mut free_locals,
        fuel,
    );

    let mut captures: Vec<ClosureCapture> = Vec::with_capacity(free_locals.len());
    let mut env_field_tys: Vec<TyIx> = Vec::with_capacity(free_locals.len());
    let mut captures_mut_ref = false;
    let mut has_move_capture = false;
    let mut any_linear = false;

    for i in 0usize..free_locals.len() {
        let lid = free_locals[i].0;
        let mutated_in_body = free_locals[i].1;
        match builder.env.lookup(lid) {
            Option::Some(slot) => {
                let loc_is_mut_ref = match hir.get_local(lid) {
                    Option::Some(loc) => match hir.get_ty(loc.ty) {
                        Option::Some(ty) => ty.is_mut_ref(),
                        Option::None => false,
                    },
                    Option::None => false,
                };
                let kind = if slot.is_mut_param || loc_is_mut_ref || mutated_in_body {
                    captures_mut_ref = true;
                    CaptureKind::ByMutRef
                } else if is_move || slot.is_linear {
                    has_move_capture = true;
                    CaptureKind::ByMove
                } else {
                    CaptureKind::BySharedRef
                };
                if slot.is_linear {
                    any_linear = true;
                }
                let field_index = u32::truncate(captures.len());
                captures.push(ClosureCapture {
                    hir_local: lid,
                    kind,
                    field_index,
                    ty: slot.ty,
                    is_linear: slot.is_linear,
                });
                env_field_tys.push(slot.ty);
            }
            Option::None => {}
        }
    }

    let env_ty = if env_field_tys.len() == 0usize {
        builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None)
    } else {
        builder.ty_builder.intern_shape(
            TyShape::Agg(Radix::from_vec(env_field_tys)),
            any_linear,
            Option::None,
        )
    };

    let has_non_static_cap = row_has_non_static_cap(hir, row);
    let closure_class = classify_closure(captures_mut_ref, has_non_static_cap);
    let fn_kind = if has_move_capture {
        FnTraitKind::FnOnce
    } else if captures_mut_ref {
        FnTraitKind::FnMut
    } else {
        FnTraitKind::Fn
    };

    let mut contract = Contract::empty();
    match hir.get_row(row) {
        Option::Some(hir_row) => {
            contract.rows = lower_hir_row(hir, hir_row);
        }
        Option::None => {}
    }
    for i in 0usize..clauses.len() {
        let cid = clauses[i];
        if (cid.index() as usize) < hir.clauses.len() {
            let kind = hir.clause(cid).kind;
            let lowered = lower_hir_clause(hir, cid, &builder.env);
            match kind {
                ClauseKind::Requires => contract.pre.push(lowered),
                ClauseKind::Ensures => contract.post.push(lowered),
                ClauseKind::Exits => contract.exits.push(lowered),
                ClauseKind::OkIf => contract.ok_if.push(lowered),
                ClauseKind::Decreases | ClauseKind::Invariant => {}
            }
        }
    }

    let lifted_fun = derive_lifted_closure_fun_id(builder.fun_id, body_id);

    ClosurePlan {
        hir_body: body_id,
        lifted_fun,
        env_ty,
        captures,
        fn_kind,
        closure_class,
        contract,
    }
}

/// Emits unboxed closure environment construction (`CoreOp::Make(plan.env_ty, 0)`) at the closure
/// creation site, returning the unboxed environment operand (never heap-allocating).
pub fn emit_closure_env_make(
    builder: &mut CoreFunBuilder,
    plan: &ClosurePlan,
    span: SourceSpan,
) -> (env_opnd: CoreOpndX) with Diag + Alloc
    ensures true
{
    if plan.captures.len() == 0usize {
        return Opnd::Lit(Val::Unit);
    }
    let mut cap_args: Vec<CoreOpndX> = Vec::with_capacity(plan.captures.len());
    for i in 0usize..plan.captures.len() {
        let cap = &plan.captures[i];
        let opnd = match builder.env.lookup(cap.hir_local) {
            Option::Some(slot) => slot.opnd.clone(),
            Option::None => Opnd::Lit(Val::Unit),
        };
        cap_args.push(opnd);
        if cap.kind == CaptureKind::ByMove || cap.is_linear {
            builder.env.mark_consumed(cap.hir_local);
        }
    }
    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    res_tys.push(plan.env_ty);
    let outs = builder.emit_op(
        tag_structural_op(CoreOp::Make(plan.env_ty, 0u64)),
        cap_args,
        res_tys,
        span,
    );
    outs[0usize].clone()
}

/// Emits a call to a closure value (`CallValue`):
/// - direct `Inst::Call(Callee::Direct(lifted_fun), ..)` when the closure's `FunId` is statically known;
/// - indirect `Inst::CallInd` through a generic `Fn*` dictionary slot otherwise;
/// writing back any copied-out `&mut` captures into `builder.env`.
pub fn emit_closure_call(
    builder: &mut CoreFunBuilder,
    plan: Option<&ClosurePlan>,
    callee_env: CoreOpndX,
    dict_slot: Option<(CoreOpndX, u32)>,
    args: Vec<CoreOpndX>,
    ret_ty: TyIx,
    ev_ptr: Option<CoreOpndX>,
    span: SourceSpan,
) -> (ret_opnd: CoreOpndX) with Diag + Alloc
    ensures true
{
    let extra_ev = if ev_ptr.is_some() { 1usize } else { 0usize };
    let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + args.len() + extra_ev);
    call_args.push(callee_env);
    for i in 0usize..args.len() {
        call_args.push(args[i].clone());
    }
    match ev_ptr {
        Option::Some(ev) => call_args.push(ev),
        Option::None => {}
    }

    let mut mut_cap_indices: Vec<usize> = Vec::new();
    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    res_tys.push(ret_ty);
    match plan {
        Option::Some(p) => {
            for i in 0usize..p.captures.len() {
                if p.captures[i].kind == CaptureKind::ByMutRef {
                    mut_cap_indices.push(i);
                    res_tys.push(p.captures[i].ty);
                }
            }
        }
        Option::None => {}
    }

    let outs = match plan {
        Option::Some(p) => {
            builder.emit_call(Callee::Direct(p.lifted_fun), call_args, res_tys, span)
        }
        Option::None => match dict_slot {
            Option::Some((dict_opnd, slot_index)) => {
                emit_dict_method_call(builder, dict_opnd, slot_index, call_args, res_tys, span)
            }
            Option::None => {
                let target = call_args[0usize].clone();
                let mut rem_args: Vec<CoreOpndX> = Vec::with_capacity(call_args.len() - 1usize);
                for i in 1usize..call_args.len() {
                    rem_args.push(call_args[i].clone());
                }
                builder.emit_call_ind(target, rem_args, res_tys, span)
            }
        },
    };

    // Write back copied-out `&mut` captures into `builder.env`.
    match plan {
        Option::Some(p) => {
            for k in 0usize..mut_cap_indices.len() {
                let cap_idx = mut_cap_indices[k];
                let cap = &p.captures[cap_idx];
                let out_pos = 1usize + k;
                if out_pos < outs.len() {
                    let was_mut_param = match builder.env.lookup(cap.hir_local) {
                        Option::Some(s) => s.is_mut_param,
                        Option::None => false,
                    };
                    builder.env.bind(
                        cap.hir_local,
                        outs[out_pos].clone(),
                        cap.ty,
                        cap.is_linear,
                        was_mut_param,
                    );
                }
            }
        }
        Option::None => {}
    }

    outs[0usize].clone()
}

/// Constructs a concrete trait dictionary record `CoreOp::Make(layout.dict_ty, 0)` populated with
/// `CoreOp::FnRef` method pointers and drop/copy glue at a generic call site.
pub fn emit_dict_construct(
    builder: &mut CoreFunBuilder,
    layout: &DictLayout,
    method_funs: &[(u32, FunId)],
    span: SourceSpan,
) -> (dict_opnd: CoreOpndX) with Diag + Alloc
    ensures true
{
    if layout.slots.len() == 0usize {
        return Opnd::Lit(Val::Unit);
    }
    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);
    let mut field_opnds: Vec<CoreOpndX> = Vec::with_capacity(layout.slots.len());
    for i in 0usize..layout.slots.len() {
        let slot_idx = layout.slots[i].0;
        let slot_ty = layout.slots[i].2;
        let mut matched_fun: Option<FunId> = Option::None;
        for m in 0usize..method_funs.len() {
            if method_funs[m].0 == slot_idx {
                matched_fun = Option::Some(method_funs[m].1);
                break;
            }
        }
        match matched_fun {
            Option::Some(fid) => {
                let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                res_tys.push(slot_ty);
                let fn_outs = builder.emit_op(
                    tag_structural_op(CoreOp::FnRef(fid)),
                    Vec::new(),
                    res_tys,
                    span,
                );
                field_opnds.push(fn_outs[0usize].clone());
            }
            Option::None => match layout.slots[i].1 {
                DictSlotKind::SuperDict(_) => {
                    field_opnds.push(Opnd::Lit(Val::Unit));
                }
                DictSlotKind::Method(_) | DictSlotKind::DropGlue | DictSlotKind::CopyGlue => {
                    let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    res_tys.push(fn_ty);
                    let fn_outs = builder.emit_op(
                        tag_structural_op(CoreOp::FnRef(FunId::from_raw(0u64))),
                        Vec::new(),
                        res_tys,
                        span,
                    );
                    field_opnds.push(fn_outs[0usize].clone());
                }
            },
        }
    }
    let mut dict_res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    dict_res_tys.push(layout.dict_ty);
    let outs = builder.emit_op(
        tag_structural_op(CoreOp::Make(layout.dict_ty, 0u64)),
        field_opnds,
        dict_res_tys,
        span,
    );
    outs[0usize].clone()
}

/// Projects method slot `slot_index` from dictionary operand `dict_opnd` via `CoreOp::Get` and
/// emits `Inst::CallInd` with `args`.
pub fn emit_dict_method_call(
    builder: &mut CoreFunBuilder,
    dict_opnd: CoreOpndX,
    slot_index: u32,
    args: Vec<CoreOpndX>,
    res_tys: Vec<TyIx>,
    span: SourceSpan,
) -> (outs: Vec<CoreOpndX>) with Alloc
    ensures outs.len() == res_tys.len()
{
    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);
    let mut get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
    get_args.push(dict_opnd);
    let mut get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    get_tys.push(fn_ty);
    let fn_outs = builder.emit_op(
        tag_structural_op(CoreOp::Get(slot_index)),
        get_args,
        get_tys,
        span,
    );
    builder.emit_call_ind(fn_outs[0usize].clone(), args, res_tys, span)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// A closure with zero captures is always first-class and needs no `&mut` copy-out slots.
#[simp]
pub law empty_captures_are_first_class()
    ensures !captures_require_second_class_spec(Seq::empty())
        && !closure_needs_mut_copy_out_spec(Seq::empty())
    by crush([captures_require_second_class_spec, closure_needs_mut_copy_out_spec, Seq::empty]);

/// Any closure that needs `&mut` copy-out slots is necessarily second-class.
pub law mut_copy_out_implies_second_class(captures: Seq<CaptureKind>)
    requires closure_needs_mut_copy_out_spec(captures)
    ensures captures_require_second_class_spec(captures)
    decreases captures.len()
{
    if captures.len() == 0 {
        by crush([closure_needs_mut_copy_out_spec])
    } else if captures.index_at(0) == CaptureKind::ByMutRef {
        by crush([captures_require_second_class_spec])
    } else {
        mut_copy_out_implies_second_class(captures.subrange(1, captures.len()));
        by crush([closure_needs_mut_copy_out_spec, captures_require_second_class_spec])
    }
}
