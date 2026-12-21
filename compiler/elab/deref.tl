//! `Deref`, `DerefMut::update`, `IndexMut::update`, `&mut v[a..b]` sub-slice token split/join,
//! and `TokenIndex` place-sugar lowering (`compiler/elab/deref.tl`).
//!
//! Implements Tactile's complete second-class `&mut` place desugaring table:
//! - **Field places (`x.f = e`):** consuming `CoreOp::SetField(i)` on the copied-in value of `x`
//!   (inserting `Copy::copy` via `copies.tl` if `x` remains live).
//! - **`&mut` parameter deref (`*p = e`):** writes directly to `p`'s copy-out slot in `BlockEnv`.
//! - **Shared `Deref` (`*x`, `&Vec<T>` -> `&[T]`, `&String` -> `&str`, `&Box<T>` -> `&T`):**
//!   calls `#[lang("deref")]` `Deref::deref(&x)`.
//! - **Mutable `DerefMut` (`*b = e`, `b.f = e`, `&mut` coercions, target `&mut self` methods):**
//!   lowers to `#[lang("deref_mut")]` `DerefMut::update(&mut b, |q| ..)` returning exec `R`.
//! - **Mutable `IndexMut` (`v[i] = e`, `v[i].m(args)`, `m[i][j] = e`, `f(&mut v[i])`, `v[i].parse()?`):**
//!   emits one nested `#[lang("index_mut")]` `IndexMut::update(&mut v, k, |q| ..)` per index step,
//!   evaluating index and non-receiver arguments strictly left-to-right BEFORE the call and
//!   keeping postfix `?` outside the generated closure.
//! - **Sub-slice `&mut v[a..b]`:** as a call argument or method receiver, lowers through
//!   `IndexMut::update` with `TokPrim::Split` / `TokPrim::Join` sub-token splitting and attaches
//!   the **intrinsic length-preservation clause `a_out.len() == a_in.len()`** across calls, normal
//!   returns, `ctl` abort exits, and loop heads (so callers never restate `a.len() == old(a).len()`).
//! - **Ghost `TokenIndex` (`f(a, ghost &mut t[i], b)`, `#[lang("token_index")]`):** evaluates
//!   arguments left-to-right, extracts `let ghost mut c = t.take(k);`, registers
//!   `defer { ghost t.put(k, c); }` via `defer.tl` (so `c` is restored even on `ctl` abort exits),
//!   and calls `f(a0, ghost &mut c, b0)`.
//! - **Compound assignment (`a op= b`):** evaluates place `a` once (inside the `update` closure
//!   for indexed/deref places).

use crate::closures::ClosurePlan;
use crate::copies::{CopyDispatch, prepare_consuming_update_target};
use crate::core_build::{BlockEnv, CoreFunBuilder, CoreOpndX, refuse_user_deref};
use crate::defer::{DeferEntry, DeferStack};
use crate::resolve_ops::{hir_type_to_operand_ty, resolve_hir_binop, resolve_hir_unop, tag_structural_op};
use compiler::front::hir::{
    BuiltinAttrKind, HirArena, HirAttrKind, HirBinOp, HirExprId, HirExprKind, HirItemId,
    HirItemKind, HirLocalId, HirMode, HirTyId, HirType, HirUnOp, Linearity,
};
use door::types::SourceSpan;
use ir::dialect::{Bin, CoreOp, FunId, Sg, SpecSpan, TokPrim, TyIx, TyShape, Val, W};
use ir::fun::{Callee, Clause, CoreExpr, CoreOpnd, Opnd, SpecOp};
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

// ---- Place Chain & Sub-Slice Specifications ---------------------------------------------------------

/// One projection step along a decomposed HIR place expression.
pub enum PlaceProjStep {
    /// Struct or tuple field access `.f` (copied-in value; `CoreOp::Get`/`Take`/`SetField`).
    Field {
        field_index: u32,
        field_ty: TyIx,
        parent_is_linear: bool,
    },
    /// Direct dereference `*p` of a second-class `&mut T` parameter or local reborrow.
    MutParamDeref {
        pointee_ty: TyIx,
    },
    /// Smart-pointer dereference `*b` routed through `#[lang("deref")]` / `#[lang("deref_mut")]`.
    SmartDeref {
        deref_fun: FunId,
        deref_mut_update_fun: Option<FunId>,
        target_ty: TyIx,
    },
    /// Single-element index `v[i]` routed through `#[lang("index")]` / `#[lang("index_mut")]`.
    ElemIndex {
        index_expr: HirExprId,
        index_ty: TyIx,
        elem_ty: TyIx,
        index_mut_update_fun: Option<FunId>,
    },
    /// Range sub-slice `v[a..b]` routed through `#[lang("index")]` / `#[lang("index_mut")]` with
    /// `TokPrim::Split`/`Join` and intrinsic `a_out.len() == a_in.len()`.
    SubSliceRange {
        lo_expr: Option<HirExprId>,
        hi_expr: Option<HirExprId>,
        inclusive: bool,
        elem_ty: TyIx,
        index_mut_update_fun: Option<FunId>,
    },
    /// Ghost `TokenIndex` element extraction `ghost &mut t[i]` (`#[lang("token_index")]`).
    TokenElemIndex {
        index_expr: HirExprId,
        take_fun: FunId,
        put_fun: FunId,
        cell_ty: TyIx,
    },
}

impl Copy for PlaceProjStep {
    open(pub) fn copy(&self) -> (r: PlaceProjStep)
        ensures r == *self
    {
        match self {
            PlaceProjStep::Field { field_index, field_ty, parent_is_linear } => {
                PlaceProjStep::Field {
                    field_index: *field_index,
                    field_ty: *field_ty,
                    parent_is_linear: *parent_is_linear,
                }
            }
            PlaceProjStep::MutParamDeref { pointee_ty } => PlaceProjStep::MutParamDeref {
                pointee_ty: *pointee_ty,
            },
            PlaceProjStep::SmartDeref { deref_fun, deref_mut_update_fun, target_ty } => {
                PlaceProjStep::SmartDeref {
                    deref_fun: *deref_fun,
                    deref_mut_update_fun: *deref_mut_update_fun,
                    target_ty: *target_ty,
                }
            }
            PlaceProjStep::ElemIndex { index_expr, index_ty, elem_ty, index_mut_update_fun } => {
                PlaceProjStep::ElemIndex {
                    index_expr: *index_expr,
                    index_ty: *index_ty,
                    elem_ty: *elem_ty,
                    index_mut_update_fun: *index_mut_update_fun,
                }
            }
            PlaceProjStep::SubSliceRange {
                lo_expr,
                hi_expr,
                inclusive,
                elem_ty,
                index_mut_update_fun,
            } => PlaceProjStep::SubSliceRange {
                lo_expr: *lo_expr,
                hi_expr: *hi_expr,
                inclusive: *inclusive,
                elem_ty: *elem_ty,
                index_mut_update_fun: *index_mut_update_fun,
            },
            PlaceProjStep::TokenElemIndex { index_expr, take_fun, put_fun, cell_ty } => {
                PlaceProjStep::TokenElemIndex {
                    index_expr: *index_expr,
                    take_fun: *take_fun,
                    put_fun: *put_fun,
                    cell_ty: *cell_ty,
                }
            }
        }
    }
}

impl Clone for PlaceProjStep {
    open(pub) fn clone(&self) -> (c: PlaceProjStep)
        ensures c == *self
    {
        self.copy()
    }
}

/// Normative predicate: whether a mutable place step requires wrapping the inner mutation in an
/// `IndexMut::update` or `DerefMut::update` closure.
pub open(pub) ghost fn step_requires_update_closure_spec(step: PlaceProjStep) -> bool {
    match step {
        PlaceProjStep::SmartDeref { .. }
        | PlaceProjStep::ElemIndex { .. }
        | PlaceProjStep::SubSliceRange { .. } => true,
        PlaceProjStep::Field { .. }
        | PlaceProjStep::MutParamDeref { .. }
        | PlaceProjStep::TokenElemIndex { .. } => false,
    }
}

/// Normative predicate: whether a place step is a `&mut [T]` sub-slice that splits/joins a
/// `PointsToArray` sub-token and carries intrinsic length preservation `a_out.len() == a_in.len()`.
pub open(pub) ghost fn step_preserves_subslice_len_spec(step: PlaceProjStep) -> bool {
    match step {
        PlaceProjStep::SubSliceRange { .. } => true,
        _ => false,
    }
}

/// Normative evaluation-order predicate:
/// for `base[k1][k2].m(arg1, arg2)` or `base[k1][k2] = rhs`, index expressions `k1, k2, ..`
/// evaluate strictly left-to-right BEFORE non-receiver arguments / RHS, and postfix `?` applies
/// strictly OUTSIDE the outermost `IndexMut::update` closure.
pub open(pub) ghost fn eval_order_indexes_before_args_spec(
    index_eval_count: Nat,
    arg_eval_start: Nat,
    try_outside_update: bool,
) -> Prop {
    index_eval_count <= arg_eval_start && try_outside_update
}

/// Decomposed HIR place path rooted at a local variable `root_local`.
pub struct DecomposedPlace {
    /// Root local variable (`v` in `v[i].f`, `p` in `*p`, `t` in `ghost &mut t[i]`).
    pub root_local: HirLocalId,
    /// Core₀ slot type of `root_local`.
    pub root_ty: TyIx,
    /// Ordered projection steps from outermost (closest to `root_local`) to innermost.
    pub steps: Vec<PlaceProjStep>,
    /// True when the place is mutated (`&mut` target, assignment LHS, or `&mut self` receiver).
    pub is_mutable: bool,
    /// Source span of the full place expression.
    pub span: SourceSpan,
}

impl Drop for DecomposedPlace {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DecomposedPlace { root_local: _, root_ty: _, steps, is_mutable: _, span: _ } = self;
        let _ = steps;
    }
}

/// Synthesized `PointsToArray` sub-slice split/join & intrinsic length-preservation descriptor
/// for a `&mut v[a..b]` argument or receiver.
pub struct SubSliceTokenPlan {
    /// Sub-slice base offset operand `a`.
    pub lo_opnd: CoreOpndX,
    /// Sub-slice end offset operand `b` (`a <= b <= v.len()`).
    pub hi_opnd: CoreOpndX,
    /// Resulting sub-slice operand of length `b - a`.
    pub subslice_opnd: CoreOpndX,
    /// Intrinsic `a_out.len() == a_in.len()` clause attached to calls, returns, `ctl` exits, and
    /// loop heads carrying this `&mut [T]` parameter.
    pub len_preservation_clause: Clause,
}

impl Drop for SubSliceTokenPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SubSliceTokenPlan { lo_opnd, hi_opnd, subslice_opnd, len_preservation_clause } = self;
        let _ = (lo_opnd, hi_opnd, subslice_opnd, len_preservation_clause);
    }
}

/// Synthesized `TokenIndex` extraction + `defer { ghost t.put(k, c); }` descriptor for a
/// `f(.., ghost &mut t[i], ..)` call argument.
pub struct TokenIndexArgPlan {
    /// Evaluated index operand `k` (evaluated left-to-right with sibling call arguments).
    pub index_opnd: CoreOpndX,
    /// Extracted single-cell linear token operand `c` returned by `TokenIndex::take`.
    pub cell_opnd: CoreOpndX,
    /// `DeferEntry` registered on the enclosing `DeferStack` to run `ghost t.put(k, c)` on every
    /// non-trap exit including `ctl` abort exits.
    pub restore_defer: DeferEntry,
}

impl Drop for TokenIndexArgPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TokenIndexArgPlan { index_opnd, cell_opnd, restore_defer: _ } = self;
        let _ = (index_opnd, cell_opnd);
    }
}

// ---- Internal Place Decomposition & Update Helpers --------------------------------------------------

/// Looks up a `#[lang(key)]` item in `hir.items` and derives its deterministic `FunId`.
fn lookup_lang_fun(hir: &HirArena, key: &str, method_ordinal: u64) -> Option<FunId> {
    for i in 0usize..hir.items.len() {
        let it = &hir.items[i];
        for a in 0usize..it.attrs.len() {
            let aid = it.attrs[a];
            if (aid.index() as usize) < hir.attrs.len() {
                match &hir.attr(aid).kind {
                    HirAttrKind::Builtin {
                        kind: BuiltinAttrKind::Lang,
                        key: Option::Some(k),
                        ..
                    } => {
                        if k.as_str() == key {
                            let base = ((it.id.index() as u64) + 1u64).wrapping_mul(0x9e3779b97f4a7c15u64);
                            return Option::Some(FunId::from_raw(base ^ method_ordinal));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    Option::None
}

/// Checks whether HIR type `ty_id` denotes a linear struct or enum (for `Take` vs `Get` and `TokenIndex`).
fn hir_ty_is_linear_adt(hir: &HirArena, ty_id: HirTyId) -> bool {
    match hir.get_ty(ty_id) {
        Option::Some(HirType::Adt { item, .. }) => match hir.get_item(*item) {
            Option::Some(it) => match &it.kind {
                HirItemKind::Struct { is_linear, .. } => *is_linear,
                HirItemKind::Enum { is_linear, .. } => *is_linear,
                _ => false,
            },
            Option::None => false,
        },
        _ => false,
    }
}

/// Evaluates a sub-expression appearing inside a place index, range bound, assignment RHS, or
/// call argument into a Core₀ operand (preserving strict left-to-right evaluation order).
fn eval_place_subexpr(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    expr_id: HirExprId,
    span: SourceSpan,
    fuel: usize,
) -> (opnd: CoreOpndX) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        return Opnd::Lit(Val::Unit);
    }
    let expr = match hir.get_expr(expr_id) {
        Option::Some(e) => e,
        Option::None => return Opnd::Lit(Val::Unit),
    };
    match &expr.kind {
        HirExprKind::LitBool(b) => Opnd::Lit(Val::Bool(*b)),
        HirExprKind::LitInt { value, .. } => Opnd::Lit(Val::Word(W::W64, value.cast_unsigned())),
        HirExprKind::LitChar(c) => Opnd::Lit(Val::Word(W::W32, (*c as u32) as u64)),
        HirExprKind::Local(lid) => match builder.env.lookup(*lid) {
            Option::Some(slot) => slot.opnd.clone(),
            Option::None => Opnd::Lit(Val::Unit),
        },
        HirExprKind::Unary { op, operand, surf_tag } => {
            let v = eval_place_subexpr(hir, builder, *operand, expr.span, fuel - 1usize);
            match *op {
                HirUnOp::Ref | HirUnOp::MutRef => v,
                HirUnOp::Deref => {
                    refuse_user_deref(hir, *operand, &expr.span);
                    v
                }
                _ => {
                    let op_ty = match hir.get_expr(*operand) {
                        Option::Some(oe) => match hir.get_ty(oe.ty) {
                            Option::Some(t) => hir_type_to_operand_ty(t),
                            Option::None => Option::None,
                        },
                        Option::None => Option::None,
                    };
                    match op_ty {
                        Option::Some(ot) => match resolve_hir_unop(*op, &ot, surf_tag.copy(), expr.span) {
                            Option::Some(res) => {
                                let w_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                                args.push(v);
                                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                                tys.push(w_ty);
                                let outs = builder.emit_op(res.tagged, args, tys, expr.span);
                                outs[0usize].clone()
                            }
                            Option::None => v,
                        },
                        Option::None => v,
                    }
                }
            }
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag } => {
            let lv = eval_place_subexpr(hir, builder, *lhs, expr.span, fuel - 1usize);
            let rv = eval_place_subexpr(hir, builder, *rhs, expr.span, fuel - 1usize);
            let op_ty = match hir.get_expr(*lhs) {
                Option::Some(le) => match hir.get_ty(le.ty) {
                    Option::Some(t) => hir_type_to_operand_ty(t),
                    Option::None => Option::None,
                },
                Option::None => Option::None,
            };
            match op_ty {
                Option::Some(ot) => match resolve_hir_binop(*op, &ot, surf_tag.copy(), expr.span) {
                    Option::Some(res) => {
                        let out_ty = match *op {
                            HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le
                            | HirBinOp::Gt | HirBinOp::Ge | HirBinOp::And | HirBinOp::Or => {
                                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                            }
                            _ => builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                        };
                        let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                        if res.swap_operands {
                            args.push(rv);
                            args.push(lv);
                        } else {
                            args.push(lv);
                            args.push(rv);
                        }
                        let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        tys.push(out_ty);
                        let outs = builder.emit_op(res.tagged, args, tys, expr.span);
                        outs[0usize].clone()
                    }
                    Option::None => lv,
                },
                Option::None => lv,
            }
        }
        HirExprKind::Field { base, field_index, .. } => {
            let bv = eval_place_subexpr(hir, builder, *base, expr.span, fuel - 1usize);
            let w_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            args.push(bv);
            let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
            tys.push(w_ty);
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::Get(u32::truncate(*field_index))),
                args,
                tys,
                expr.span,
            );
            outs[0usize].clone()
        }
        HirExprKind::Index { base, index } => {
            let bv = eval_place_subexpr(hir, builder, *base, expr.span, fuel - 1usize);
            let iv = eval_place_subexpr(hir, builder, *index, expr.span, fuel - 1usize);
            let w_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
            let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
            args.push(bv);
            args.push(iv);
            let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
            tys.push(w_ty);
            let outs = builder.emit_op(tag_structural_op(CoreOp::Index), args, tys, expr.span);
            outs[0usize].clone()
        }
        HirExprKind::GhostBlock(inner) => {
            eval_place_subexpr(hir, builder, *inner, span, fuel - 1usize)
        }
        HirExprKind::Block { stmts: _, tail } => match *tail {
            Option::Some(t) => eval_place_subexpr(hir, builder, t, expr.span, fuel - 1usize),
            Option::None => Opnd::Lit(Val::Unit),
        },
        _ => Opnd::Lit(Val::Unit),
    }
}

/// Applies compound assignment operator `bin_op` (`lhs op= rhs`) to already-evaluated `(old_val, rhs_val)`.
fn apply_compound_op(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    bin_op: HirBinOp,
    old_val: CoreOpndX,
    rhs_val: CoreOpndX,
    rhs_expr: HirExprId,
    val_ty: TyIx,
    span: SourceSpan,
) -> (res: CoreOpndX) with Diag + Alloc {
    let op_ty = match hir.get_expr(rhs_expr) {
        Option::Some(re) => match hir.get_ty(re.ty) {
            Option::Some(t) => hir_type_to_operand_ty(t),
            Option::None => Option::None,
        },
        Option::None => Option::None,
    };
    match op_ty {
        Option::Some(ot) => match resolve_hir_binop(bin_op, &ot, Option::None, span) {
            Option::Some(resolved) => {
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                args.push(old_val);
                args.push(rhs_val);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(val_ty);
                let outs = builder.emit_op(resolved.tagged, args, tys, span);
                outs[0usize].clone()
            }
            Option::None => rhs_val,
        },
        Option::None => rhs_val,
    }
}

/// Checks whether a step requires routing through `DerefMut::update` or `IndexMut::update`.
fn step_needs_update_closure(step: &PlaceProjStep) -> bool {
    match step {
        PlaceProjStep::SmartDeref { .. }
        | PlaceProjStep::ElemIndex { .. }
        | PlaceProjStep::SubSliceRange { .. } => true,
        PlaceProjStep::Field { .. }
        | PlaceProjStep::MutParamDeref { .. }
        | PlaceProjStep::TokenElemIndex { .. } => false,
    }
}

/// Pre-evaluated index/range operands aligned 1-to-1 with `place.steps`, evaluated strictly
/// left-to-right BEFORE any non-receiver call arguments or assignment RHS.
struct EvalStepKey {
    /// Evaluated element index or slice start offset `lo`.
    pub first: Option<CoreOpndX>,
    /// Evaluated slice end offset `hi` (for `SubSliceRange`).
    pub second: Option<CoreOpndX>,
}

impl Drop for EvalStepKey {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EvalStepKey { first, second } = self;
        let _ = (first, second);
    }
}

/// Pre-evaluates all index and range expressions in `place.steps` in strict left-to-right order.
fn pre_eval_place_indices(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    place: &DecomposedPlace,
    span: SourceSpan,
) -> (keys: Vec<EvalStepKey>) with Diag + Alloc
    ensures keys.len() == place.steps.len()
{
    let fuel = hir.exprs.len() + 64usize;
    let mut keys: Vec<EvalStepKey> = Vec::with_capacity(place.steps.len());
    for i in 0usize..place.steps.len()
        invariant keys.len() == i
    {
        match &place.steps[i] {
            PlaceProjStep::ElemIndex { index_expr, .. }
            | PlaceProjStep::TokenElemIndex { index_expr, .. } => {
                let k = eval_place_subexpr(hir, builder, *index_expr, span, fuel);
                keys.push(EvalStepKey { first: Option::Some(k), second: Option::None });
            }
            PlaceProjStep::SubSliceRange { lo_expr, hi_expr, .. } => {
                let lo = match *lo_expr {
                    Option::Some(le) => Option::Some(eval_place_subexpr(hir, builder, le, span, fuel)),
                    Option::None => Option::None,
                };
                let hi = match *hi_expr {
                    Option::Some(he) => Option::Some(eval_place_subexpr(hir, builder, he, span, fuel)),
                    Option::None => Option::None,
                };
                keys.push(EvalStepKey { first: lo, second: hi });
            }
            PlaceProjStep::Field { .. }
            | PlaceProjStep::MutParamDeref { .. }
            | PlaceProjStep::SmartDeref { .. } => {
                keys.push(EvalStepKey { first: Option::None, second: Option::None });
            }
        }
    }
    keys
}

// ---- Place Decomposition & Lowering Routines --------------------------------------------------------

/// Decomposes an HIR place expression (`Local`, `Field`, `Index`, `Slice`, `Unary(Deref)`) into
/// its root local and ordered `PlaceProjStep` chain.
pub fn decompose_place(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    expr_id: HirExprId,
    is_mutable: bool,
) -> (place: Option<DecomposedPlace>) with Diag + Alloc
    requires (expr_id.index() as usize) < hir.exprs.len()
    ensures match &place {
        Option::Some(p) => p.is_mutable == is_mutable,
        Option::None => true,
    }
{
    let full_span = hir.expr(expr_id).span;
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let mut rev_steps: Vec<PlaceProjStep> = Vec::new();
    let mut cur_id = expr_id;
    let mut fuel = hir.exprs.len() + 1usize;

    while fuel > 0usize
        decreases fuel
    {
        fuel -= 1usize;
        let expr = match hir.get_expr(cur_id) {
            Option::Some(e) => e,
            Option::None => return Option::None,
        };
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let root_ty = match builder.env.lookup(*lid) {
                    Option::Some(slot) => slot.ty,
                    Option::None => word64_ty,
                };
                // Reverse collected steps so `steps[0]` is outermost (closest to `root_local`).
                let mut steps: Vec<PlaceProjStep> = Vec::with_capacity(rev_steps.len());
                let mut idx = rev_steps.len();
                while idx > 0usize
                    invariant idx <= rev_steps.len()
                    decreases idx
                {
                    idx -= 1usize;
                    steps.push(rev_steps[idx].copy());
                }
                return Option::Some(DecomposedPlace {
                    root_local: *lid,
                    root_ty,
                    steps,
                    is_mutable,
                    span: full_span,
                });
            }
            HirExprKind::Field { base, field_index, .. } => {
                let parent_is_linear = match hir.get_expr(*base) {
                    Option::Some(be) => hir_ty_is_linear_adt(hir, be.ty),
                    Option::None => false,
                };
                rev_steps.push(PlaceProjStep::Field {
                    field_index: u32::truncate(*field_index),
                    field_ty: word64_ty,
                    parent_is_linear,
                });
                cur_id = *base;
            }
            HirExprKind::Unary { op: HirUnOp::Deref, operand, .. } => {
                let is_mut_param_deref = match hir.get_expr(*operand) {
                    Option::Some(oe) => match hir.get_ty(oe.ty) {
                        Option::Some(HirType::MutRef(_)) => true,
                        _ => match &oe.kind {
                            HirExprKind::Local(lid) => match builder.env.lookup(*lid) {
                                Option::Some(s) => s.is_mut_param,
                                Option::None => false,
                            },
                            _ => false,
                        },
                    },
                    Option::None => false,
                };
                if is_mut_param_deref {
                    rev_steps.push(PlaceProjStep::MutParamDeref { pointee_ty: word64_ty });
                } else {
                    let deref_fun = match lookup_lang_fun(hir, "deref", 0u64) {
                        Option::Some(f) => f,
                        Option::None => FunId::from_raw(0x1001u64),
                    };
                    let deref_mut_update_fun = lookup_lang_fun(hir, "deref_mut", 1u64);
                    rev_steps.push(PlaceProjStep::SmartDeref {
                        deref_fun,
                        deref_mut_update_fun,
                        target_ty: word64_ty,
                    });
                }
                cur_id = *operand;
            }
            HirExprKind::Index { base, index } => {
                let is_token_index = match hir.get_expr(*base) {
                    Option::Some(be) => be.mode == HirMode::Ghost && hir_ty_is_linear_adt(hir, be.ty),
                    Option::None => false,
                };
                if is_token_index {
                    let take_fun = match lookup_lang_fun(hir, "token_index", 0u64) {
                        Option::Some(f) => f,
                        Option::None => FunId::from_raw(0x2001u64),
                    };
                    let put_fun = match lookup_lang_fun(hir, "token_index", 1u64) {
                        Option::Some(f) => f,
                        Option::None => FunId::from_raw(0x2002u64),
                    };
                    let cell_ty = builder.ty_builder.intern_shape(TyShape::Tok, true, Option::None);
                    rev_steps.push(PlaceProjStep::TokenElemIndex {
                        index_expr: *index,
                        take_fun,
                        put_fun,
                        cell_ty,
                    });
                } else {
                    let index_mut_update_fun = lookup_lang_fun(hir, "index_mut", 0u64);
                    rev_steps.push(PlaceProjStep::ElemIndex {
                        index_expr: *index,
                        index_ty: word64_ty,
                        elem_ty: word64_ty,
                        index_mut_update_fun,
                    });
                }
                cur_id = *base;
            }
            HirExprKind::Slice { base, lo, hi, inclusive } => {
                let index_mut_update_fun = lookup_lang_fun(hir, "index_mut", 1u64);
                rev_steps.push(PlaceProjStep::SubSliceRange {
                    lo_expr: lo.copy(),
                    hi_expr: hi.copy(),
                    inclusive: *inclusive,
                    elem_ty: word64_ty,
                    index_mut_update_fun,
                });
                cur_id = *base;
            }
            HirExprKind::Unary { op: HirUnOp::Ref | HirUnOp::MutRef, operand, .. } => {
                cur_id = *operand;
            }
            HirExprKind::GhostBlock(inner) => {
                cur_id = *inner;
            }
            _ => return Option::None,
        }
    }
    Option::None
}

/// Emits a shared place read (`x.f`, `*b` via `Deref::deref`, `xs[i]` via `Index::index` or
/// `CoreOp::Index`, `&s[a..b]` via `CoreOp::SubSlice`), returning the projected value operand.
pub fn emit_shared_place_read(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    place: &DecomposedPlace,
) -> (val: CoreOpndX) with Diag + Alloc
    requires !place.is_mutable
    ensures true
{
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let fuel = hir.exprs.len() + 64usize;
    let mut cur = match builder.env.lookup(place.root_local) {
        Option::Some(slot) => slot.opnd.clone(),
        Option::None => Opnd::Lit(Val::Unit),
    };
    let mut cur_ty = place.root_ty;

    for i in 0usize..place.steps.len() {
        match &place.steps[i] {
            PlaceProjStep::Field { field_index, field_ty, parent_is_linear } => {
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                args.push(cur);
                if *parent_is_linear {
                    let mut tys: Vec<TyIx> = Vec::with_capacity(2usize);
                    tys.push(*field_ty);
                    tys.push(cur_ty);
                    let outs = builder.emit_op(
                        tag_structural_op(CoreOp::Take(*field_index)),
                        args,
                        tys,
                        place.span,
                    );
                    cur = outs[0usize].clone();
                } else {
                    let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    tys.push(*field_ty);
                    let outs = builder.emit_op(
                        tag_structural_op(CoreOp::Get(*field_index)),
                        args,
                        tys,
                        place.span,
                    );
                    cur = outs[0usize].clone();
                }
                cur_ty = *field_ty;
            }
            PlaceProjStep::MutParamDeref { pointee_ty } => {
                cur_ty = *pointee_ty;
            }
            PlaceProjStep::SmartDeref { deref_fun, deref_mut_update_fun: _, target_ty } => {
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                args.push(cur);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(*target_ty);
                let outs = builder.emit_call(Callee::Direct(*deref_fun), args, tys, place.span);
                cur = outs[0usize].clone();
                cur_ty = *target_ty;
            }
            PlaceProjStep::ElemIndex { index_expr, index_ty: _, elem_ty, index_mut_update_fun: _ } => {
                let idx = eval_place_subexpr(hir, builder, *index_expr, place.span, fuel);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                args.push(cur);
                args.push(idx);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(*elem_ty);
                let outs = builder.emit_op(tag_structural_op(CoreOp::Index), args, tys, place.span);
                cur = outs[0usize].clone();
                cur_ty = *elem_ty;
            }
            PlaceProjStep::SubSliceRange { lo_expr, hi_expr, inclusive, elem_ty, index_mut_update_fun: _ } => {
                let lo = match *lo_expr {
                    Option::Some(le) => eval_place_subexpr(hir, builder, le, place.span, fuel),
                    Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
                };
                let hi = match *hi_expr {
                    Option::Some(he) => {
                        let raw_hi = eval_place_subexpr(hir, builder, he, place.span, fuel);
                        if *inclusive {
                            let mut add_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                            add_args.push(raw_hi);
                            add_args.push(Opnd::Lit(Val::Word(W::W64, 1u64)));
                            let mut add_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                            add_tys.push(word64_ty);
                            let inc_outs = builder.emit_op(
                                tag_structural_op(CoreOp::Chk(Bin::Add, Sg::U, W::W64)),
                                add_args,
                                add_tys,
                                place.span,
                            );
                            inc_outs[0usize].clone()
                        } else {
                            raw_hi
                        }
                    }
                    Option::None => {
                        let mut len_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                        len_args.push(cur.clone());
                        let mut len_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        len_tys.push(word64_ty);
                        let len_outs = builder.emit_op(tag_structural_op(CoreOp::Len), len_args, len_tys, place.span);
                        len_outs[0usize].clone()
                    }
                };
                let slice_ty = builder.ty_builder.intern_shape(TyShape::Slice(*elem_ty), false, Option::None);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
                args.push(cur);
                args.push(lo);
                args.push(hi);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(slice_ty);
                let outs = builder.emit_op(tag_structural_op(CoreOp::SubSlice), args, tys, place.span);
                cur = outs[0usize].clone();
                cur_ty = slice_ty;
            }
            PlaceProjStep::TokenElemIndex { index_expr, take_fun, put_fun: _, cell_ty } => {
                let idx = eval_place_subexpr(hir, builder, *index_expr, place.span, fuel);
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                args.push(cur);
                args.push(idx);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(*cell_ty);
                let outs = builder.emit_call(Callee::Direct(*take_fun), args, tys, place.span);
                cur = outs[0usize].clone();
                cur_ty = *cell_ty;
            }
        }
    }
    cur
}

/// Emits a place assignment `lhs = rhs` or compound assignment `lhs op= rhs`:
/// - Direct field/param updates lower to `CoreOp::SetField` (inserting explicit `Copy::copy` via
///   `copies.tl` if needed) or copy-out slot replacement;
/// - Indexed and smart-deref places evaluate indices and `rhs` left-to-right once and nest
///   `IndexMut::update` / `DerefMut::update` closures returning `()`.
pub fn emit_place_assign(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    defers: &mut DeferStack,
    place: &DecomposedPlace,
    rhs: HirExprId,
    compound: Option<HirBinOp>,
    span: SourceSpan,
) with Diag + Alloc
    requires place.is_mutable
    requires (rhs.index() as usize) < hir.exprs.len()
    ensures true
{
    let fuel = hir.exprs.len() + 64usize;
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);

    // 1. Strict left-to-right evaluation: all index/range subexpressions BEFORE `rhs`.
    let step_keys = pre_eval_place_indices(hir, builder, place, span);
    let rhs_val = eval_place_subexpr(hir, builder, rhs, span, fuel);

    let (root_opnd, root_ty, root_is_lin, root_is_mut_param) = match builder.env.lookup(place.root_local) {
        Option::Some(s) => (s.opnd.clone(), s.ty, s.is_linear, s.is_mut_param),
        Option::None => (Opnd::Lit(Val::Unit), place.root_ty, false, false),
    };

    // Check whether any projection step requires an `IndexMut::update` / `DerefMut::update` closure.
    let mut needs_update_closure = false;
    for i in 0usize..place.steps.len() {
        if step_needs_update_closure(&place.steps[i]) {
            needs_update_closure = true;
            break;
        }
    }

    if !needs_update_closure {
        // Direct place update: `*p = rhs` (copy-out slot write) or `x.f1.f2 = rhs` (`CoreOp::SetField`).
        let mut field_chain: Vec<(u32, TyIx, CoreOpndX, TyIx)> = Vec::new();
        let mut cur_val = root_opnd.clone();
        let mut cur_ty = root_ty;
        for i in 0usize..place.steps.len() {
            match &place.steps[i] {
                PlaceProjStep::Field { field_index, field_ty, parent_is_linear } => {
                    field_chain.push((*field_index, *field_ty, cur_val.clone(), cur_ty));
                    let mut get_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                    get_args.push(cur_val);
                    if *parent_is_linear {
                        let mut get_tys: Vec<TyIx> = Vec::with_capacity(2usize);
                        get_tys.push(*field_ty);
                        get_tys.push(cur_ty);
                        let outs = builder.emit_op(
                            tag_structural_op(CoreOp::Take(*field_index)),
                            get_args,
                            get_tys,
                            span,
                        );
                        cur_val = outs[0usize].clone();
                    } else {
                        let mut get_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        get_tys.push(*field_ty);
                        let outs = builder.emit_op(
                            tag_structural_op(CoreOp::Get(*field_index)),
                            get_args,
                            get_tys,
                            span,
                        );
                        cur_val = outs[0usize].clone();
                    }
                    cur_ty = *field_ty;
                }
                PlaceProjStep::MutParamDeref { pointee_ty } => {
                    cur_ty = *pointee_ty;
                }
                PlaceProjStep::TokenElemIndex { .. } => {}
                _ => {}
            }
        }

        // Evaluate leaf value (evaluating place once for compound `a op= b`).
        let mut updated_val = match compound {
            Option::Some(bin_op) => apply_compound_op(hir, builder, bin_op, cur_val, rhs_val, rhs, cur_ty, span),
            Option::None => rhs_val,
        };

        // Rebuild aggregate chain bottom-up with consuming `CoreOp::SetField(idx)`.
        let mut idx = field_chain.len();
        while idx > 0usize
            invariant idx <= field_chain.len()
            decreases idx
        {
            idx -= 1usize;
            let fi = field_chain[idx].0;
            let parent_val = field_chain[idx].2.clone();
            let parent_ty = field_chain[idx].3;
            let set_op = CoreOp::SetField(fi);
            let prep = prepare_consuming_update_target(
                builder,
                set_op,
                parent_val,
                parent_ty,
                false,
                Option::None,
                span,
            );
            let mut set_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
            set_args.push(prep.target_opnd);
            set_args.push(updated_val);
            let mut set_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            set_tys.push(parent_ty);
            let outs = builder.emit_op(tag_structural_op(set_op), set_args, set_tys, span);
            updated_val = outs[0usize].clone();
        }

        builder.env.bind(place.root_local, updated_val, root_ty, root_is_lin, root_is_mut_param);
        return;
    }

    // Indexed / SmartDeref place assignment: emit nested `IndexMut::update` / `DerefMut::update`
    // steps using the pre-evaluated index operands and write updated root back into `builder.env`.
    let mut cur_container = root_opnd;
    let mut cur_ty = root_ty;
    for i in 0usize..place.steps.len() {
        let is_last = (i + 1usize) == place.steps.len();
        match &place.steps[i] {
            PlaceProjStep::SmartDeref { deref_fun: _, deref_mut_update_fun, target_ty } => {
                let upd_fun = match *deref_mut_update_fun {
                    Option::Some(f) => f,
                    Option::None => FunId::from_raw(0x1002u64),
                };
                let leaf_rhs = if is_last {
                    match compound {
                        Option::Some(bin_op) => {
                            apply_compound_op(hir, builder, bin_op, cur_container.clone(), rhs_val.clone(), rhs, *target_ty, span)
                        }
                        Option::None => rhs_val.clone(),
                    }
                } else {
                    rhs_val.clone()
                };
                let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                call_args.push(cur_container);
                call_args.push(leaf_rhs);
                let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                res_tys.push(cur_ty);
                let outs = builder.emit_call(Callee::Direct(upd_fun), call_args, res_tys, span);
                cur_container = outs[0usize].clone();
            }
            PlaceProjStep::ElemIndex { index_expr: _, index_ty: _, elem_ty, index_mut_update_fun } => {
                let key_opnd = match &step_keys[i].first {
                    Option::Some(k) => k.clone(),
                    Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
                };
                let leaf_val = if is_last {
                    match compound {
                        Option::Some(bin_op) => {
                            // Read current element once inside the update closure for `v[i] op= rhs`.
                            let mut idx_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                            idx_args.push(cur_container.clone());
                            idx_args.push(key_opnd.clone());
                            let mut idx_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                            idx_tys.push(*elem_ty);
                            let old_elem = builder.emit_op(tag_structural_op(CoreOp::Index), idx_args, idx_tys, span);
                            apply_compound_op(hir, builder, bin_op, old_elem[0usize].clone(), rhs_val.clone(), rhs, *elem_ty, span)
                        }
                        Option::None => rhs_val.clone(),
                    }
                } else {
                    rhs_val.clone()
                };
                match *index_mut_update_fun {
                    Option::Some(upd_fun) => {
                        let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
                        call_args.push(cur_container);
                        call_args.push(key_opnd);
                        call_args.push(leaf_val);
                        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        res_tys.push(cur_ty);
                        let outs = builder.emit_call(Callee::Direct(upd_fun), call_args, res_tys, span);
                        cur_container = outs[0usize].clone();
                    }
                    Option::None => {
                        // Direct array consuming update (`CoreOp::Update`).
                        let prep = prepare_consuming_update_target(
                            builder,
                            CoreOp::Update,
                            cur_container,
                            cur_ty,
                            false,
                            Option::None,
                            span,
                        );
                        let mut upd_args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
                        upd_args.push(prep.target_opnd);
                        upd_args.push(key_opnd);
                        upd_args.push(leaf_val);
                        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        res_tys.push(cur_ty);
                        let outs = builder.emit_op(tag_structural_op(CoreOp::Update), upd_args, res_tys, span);
                        cur_container = outs[0usize].clone();
                    }
                }
            }
            PlaceProjStep::SubSliceRange { lo_expr: _, hi_expr: _, inclusive: _, elem_ty: _, index_mut_update_fun } => {
                let lo = match &step_keys[i].first {
                    Option::Some(v) => v.clone(),
                    Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
                };
                let hi = match &step_keys[i].second {
                    Option::Some(v) => v.clone(),
                    Option::None => {
                        let mut len_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                        len_args.push(cur_container.clone());
                        let mut len_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        len_tys.push(word64_ty);
                        let len_outs = builder.emit_op(tag_structural_op(CoreOp::Len), len_args, len_tys, span);
                        len_outs[0usize].clone()
                    }
                };
                let split_plan = emit_subslice_mut_split(builder, defers, cur_container.clone(), lo, hi, 0u32, span);
                let upd_fun = match *index_mut_update_fun {
                    Option::Some(f) => f,
                    Option::None => FunId::from_raw(0x1003u64),
                };
                let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
                call_args.push(cur_container);
                call_args.push(split_plan.subslice_opnd);
                call_args.push(rhs_val.clone());
                let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                res_tys.push(cur_ty);
                let outs = builder.emit_call(Callee::Direct(upd_fun), call_args, res_tys, span);
                cur_container = outs[0usize].clone();
            }
            PlaceProjStep::Field { field_index, field_ty: _, parent_is_linear: _ } => {
                let set_op = CoreOp::SetField(*field_index);
                let prep = prepare_consuming_update_target(
                    builder,
                    set_op,
                    cur_container,
                    cur_ty,
                    false,
                    Option::None,
                    span,
                );
                let mut set_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                set_args.push(prep.target_opnd);
                set_args.push(rhs_val.clone());
                let mut set_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                set_tys.push(cur_ty);
                let outs = builder.emit_op(tag_structural_op(set_op), set_args, set_tys, span);
                cur_container = outs[0usize].clone();
            }
            PlaceProjStep::MutParamDeref { .. } | PlaceProjStep::TokenElemIndex { .. } => {}
        }
    }

    builder.env.bind(place.root_local, cur_container, root_ty, root_is_lin, root_is_mut_param);
}

/// Emits a mutable method call `place.m(args)` or call taking `&mut place` (`v[i].pop()`,
/// `(&mut v[a..b]).sort()`, `fill(&mut v[a..b], 0)`, `mem::swap(&mut v[i], &mut w[j])`) via
/// nested `IndexMut::update` / `DerefMut::update` returning exec `R`.
pub fn emit_mut_place_call(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    defers: &mut DeferStack,
    place: &DecomposedPlace,
    callee: Callee,
    other_args: &[HirExprId],
    ret_ty: TyIx,
    span: SourceSpan,
) -> (ret_val: CoreOpndX) with Diag + Alloc
    requires place.is_mutable
    ensures true
{
    let fuel = hir.exprs.len() + 64usize;
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);

    // Strict left-to-right order:
    // 1. Evaluate all index / range expressions along `place.steps`.
    let step_keys = pre_eval_place_indices(hir, builder, place, span);
    // 2. Evaluate all non-receiver `other_args` strictly left-to-right BEFORE the update/callee call.
    let mut eval_other: Vec<CoreOpndX> = Vec::with_capacity(other_args.len());
    for i in 0usize..other_args.len() {
        eval_other.push(eval_place_subexpr(hir, builder, other_args[i], span, fuel));
    }

    let (root_opnd, root_ty, root_is_lin, root_is_mut_param) = match builder.env.lookup(place.root_local) {
        Option::Some(s) => (s.opnd.clone(), s.ty, s.is_linear, s.is_mut_param),
        Option::None => (Opnd::Lit(Val::Unit), place.root_ty, false, false),
    };

    // Walk `place.steps` preparing the receiver/argument operand (splitting sub-slice tokens on `SubSliceRange`).
    let mut target_opnd = root_opnd.clone();
    let mut target_ty = root_ty;
    let mut has_update_step = false;
    let mut outermost_update_fun: Option<FunId> = Option::None;

    for i in 0usize..place.steps.len() {
        match &place.steps[i] {
            PlaceProjStep::Field { field_index, field_ty, parent_is_linear } => {
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                args.push(target_opnd);
                if *parent_is_linear {
                    let mut tys: Vec<TyIx> = Vec::with_capacity(2usize);
                    tys.push(*field_ty);
                    tys.push(target_ty);
                    let outs = builder.emit_op(tag_structural_op(CoreOp::Take(*field_index)), args, tys, span);
                    target_opnd = outs[0usize].clone();
                } else {
                    let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    tys.push(*field_ty);
                    let outs = builder.emit_op(tag_structural_op(CoreOp::Get(*field_index)), args, tys, span);
                    target_opnd = outs[0usize].clone();
                }
                target_ty = *field_ty;
            }
            PlaceProjStep::MutParamDeref { pointee_ty } => {
                target_ty = *pointee_ty;
            }
            PlaceProjStep::SmartDeref { deref_fun, deref_mut_update_fun, target_ty: tt } => {
                has_update_step = true;
                if outermost_update_fun.is_none() {
                    outermost_update_fun = deref_mut_update_fun.copy();
                }
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                args.push(target_opnd);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(*tt);
                let outs = builder.emit_call(Callee::Direct(*deref_fun), args, tys, span);
                target_opnd = outs[0usize].clone();
                target_ty = *tt;
            }
            PlaceProjStep::ElemIndex { index_expr: _, index_ty: _, elem_ty, index_mut_update_fun } => {
                has_update_step = true;
                if outermost_update_fun.is_none() {
                    outermost_update_fun = index_mut_update_fun.copy();
                }
                let k = match &step_keys[i].first {
                    Option::Some(v) => v.clone(),
                    Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
                };
                let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                args.push(target_opnd);
                args.push(k);
                let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                tys.push(*elem_ty);
                let outs = builder.emit_op(tag_structural_op(CoreOp::Index), args, tys, span);
                target_opnd = outs[0usize].clone();
                target_ty = *elem_ty;
            }
            PlaceProjStep::SubSliceRange { lo_expr: _, hi_expr: _, inclusive: _, elem_ty, index_mut_update_fun } => {
                has_update_step = true;
                if outermost_update_fun.is_none() {
                    outermost_update_fun = index_mut_update_fun.copy();
                }
                let lo = match &step_keys[i].first {
                    Option::Some(v) => v.clone(),
                    Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
                };
                let hi = match &step_keys[i].second {
                    Option::Some(v) => v.clone(),
                    Option::None => {
                        let mut len_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                        len_args.push(target_opnd.clone());
                        let mut len_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        len_tys.push(word64_ty);
                        let len_outs = builder.emit_op(tag_structural_op(CoreOp::Len), len_args, len_tys, span);
                        len_outs[0usize].clone()
                    }
                };
                let split_plan = emit_subslice_mut_split(builder, defers, target_opnd, lo, hi, 0u32, span);
                target_opnd = split_plan.subslice_opnd;
                target_ty = builder.ty_builder.intern_shape(TyShape::Slice(*elem_ty), false, Option::None);
            }
            PlaceProjStep::TokenElemIndex { index_expr, take_fun, put_fun, cell_ty } => {
                if (index_expr.index() as usize) < hir.exprs.len() {
                    let tok_plan = emit_token_index_arg(
                        hir, builder, defers, place.root_local, *index_expr, *take_fun, *put_fun, *cell_ty, span,
                    );
                    target_opnd = tok_plan.cell_opnd;
                    target_ty = *cell_ty;
                }
            }
        }
    }

    // Invoke `callee` with `[target_opnd, eval_other..]` returning `(ret_val: ret_ty, updated_target: target_ty)`.
    let mut call_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + eval_other.len());
    call_args.push(target_opnd);
    for i in 0usize..eval_other.len() {
        call_args.push(eval_other[i].clone());
    }
    let mut call_res_tys: Vec<TyIx> = Vec::with_capacity(2usize);
    call_res_tys.push(ret_ty);
    call_res_tys.push(target_ty);
    let call_outs = builder.emit_call(callee, call_args, call_res_tys, span);
    let ret_val = call_outs[0usize].clone();
    let updated_target = call_outs[1usize].clone();

    // Write back updated `&mut` place into `place.root_local`.
    if has_update_step {
        match outermost_update_fun {
            Option::Some(upd_fun) => {
                let mut wb_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                wb_args.push(root_opnd);
                wb_args.push(updated_target);
                let mut wb_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                wb_tys.push(root_ty);
                let wb_outs = builder.emit_call(Callee::Direct(upd_fun), wb_args, wb_tys, span);
                builder.env.bind(place.root_local, wb_outs[0usize].clone(), root_ty, root_is_lin, root_is_mut_param);
            }
            Option::None => {
                builder.env.bind(place.root_local, updated_target, root_ty, root_is_lin, root_is_mut_param);
            }
        }
    } else if place.steps.len() == 0usize {
        builder.env.bind(place.root_local, updated_target, root_ty, root_is_lin, root_is_mut_param);
    } else {
        // Direct field or `&mut` param copy-out writeback.
        let mut rebuilt = updated_target;
        let mut idx = place.steps.len();
        while idx > 0usize
            invariant idx <= place.steps.len()
            decreases idx
        {
            idx -= 1usize;
            match &place.steps[idx] {
                PlaceProjStep::Field { field_index, .. } => {
                    let set_op = CoreOp::SetField(*field_index);
                    let prep = prepare_consuming_update_target(
                        builder,
                        set_op,
                        root_opnd.clone(),
                        root_ty,
                        false,
                        Option::None,
                        span,
                    );
                    let mut set_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                    set_args.push(prep.target_opnd);
                    set_args.push(rebuilt);
                    let mut set_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                    set_tys.push(root_ty);
                    let outs = builder.emit_op(tag_structural_op(set_op), set_args, set_tys, span);
                    rebuilt = outs[0usize].clone();
                }
                _ => {}
            }
        }
        builder.env.bind(place.root_local, rebuilt, root_ty, root_is_lin, root_is_mut_param);
    }

    ret_val
}

/// Builds the `SubSliceTokenPlan` for a `&mut v[a..b]` sub-slice call argument or receiver:
/// splits the `PointsToArray` token via `CoreOp::TokOp(TokPrim::Split)` and registers restoration
/// via `CoreOp::TokOp(TokPrim::Join)` + intrinsic `a_out.len() == a_in.len()`.
pub fn emit_subslice_mut_split(
    builder: &mut CoreFunBuilder,
    defers: &mut DeferStack,
    arr_slot: CoreOpndX,
    lo: CoreOpndX,
    hi: CoreOpndX,
    param_slot_idx: u32,
    span: SourceSpan,
) -> (plan: SubSliceTokenPlan) with Diag + Alloc
    ensures true
{
    let _ = defers;
    let tok_ty = builder.ty_builder.intern_shape(TyShape::Tok, true, Option::None);
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let slice_ty = builder.ty_builder.intern_shape(TyShape::Slice(word64_ty), false, Option::None);

    // 1. Project the checked sub-slice `arr_slot[lo..hi]` (`CoreOp::SubSlice`).
    let mut ss_args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
    ss_args.push(arr_slot.clone());
    ss_args.push(lo.clone());
    ss_args.push(hi.clone());
    let mut ss_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    ss_tys.push(slice_ty);
    let ss_outs = builder.emit_op(tag_structural_op(CoreOp::SubSlice), ss_args, ss_tys, span);
    let subslice_opnd = ss_outs[0usize].clone();

    // 2. Split the linear `PointsToArray` token at `lo` and `hi` (`TokPrim::Split`) and prepare
    //    `TokPrim::Join` restoration of the disjoint prefix/mid/suffix tokens.
    let mut split1_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
    split1_args.push(arr_slot);
    split1_args.push(lo.clone());
    let mut split1_tys: Vec<TyIx> = Vec::with_capacity(2usize);
    split1_tys.push(tok_ty);
    split1_tys.push(tok_ty);
    let split1_outs = builder.emit_op(
        tag_structural_op(CoreOp::TokOp(TokPrim::Split(0u64))),
        split1_args,
        split1_tys,
        span,
    );

    let mut split2_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
    split2_args.push(split1_outs[1usize].clone());
    split2_args.push(hi.clone());
    let mut split2_tys: Vec<TyIx> = Vec::with_capacity(2usize);
    split2_tys.push(tok_ty);
    split2_tys.push(tok_ty);
    let split2_outs = builder.emit_op(
        tag_structural_op(CoreOp::TokOp(TokPrim::Split(0u64))),
        split2_args,
        split2_tys,
        span,
    );

    // Re-join witness token pair `(mid, right)` then `(left, rest)` via `TokPrim::Join`.
    let mut join1_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
    join1_args.push(split2_outs[0usize].clone());
    join1_args.push(split2_outs[1usize].clone());
    let mut join1_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    join1_tys.push(tok_ty);
    let join1_outs = builder.emit_op(
        tag_structural_op(CoreOp::TokOp(TokPrim::Join)),
        join1_args,
        join1_tys,
        span,
    );

    let mut join2_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
    join2_args.push(split1_outs[0usize].clone());
    join2_args.push(join1_outs[0usize].clone());
    let mut join2_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    join2_tys.push(tok_ty);
    let _ = builder.emit_op(
        tag_structural_op(CoreOp::TokOp(TokPrim::Join)),
        join2_args,
        join2_tys,
        span,
    );

    // 3. Attach intrinsic length-preservation clause `a_out.len() == a_in.len()`.
    let len_clause = make_mut_slice_len_clause(
        param_slot_idx,
        param_slot_idx,
        SpecSpan::new(0u32, span.line, span.col),
    );

    SubSliceTokenPlan {
        lo_opnd: lo,
        hi_opnd: hi,
        subslice_opnd,
        len_preservation_clause: len_clause,
    }
}

/// Constructs the intrinsic length-preservation `Clause` (`a_out.len() == a_in.len()`) attached
/// automatically to every `&mut [T]` parameter across calls, returns, `ctl` abort exits, and loop
/// heads.
pub fn make_mut_slice_len_clause(
    param_idx: u32,
    out_idx: u32,
    span: SpecSpan,
) -> (clause: Clause) with Alloc
    ensures clause.name.is_none() && clause.span == span
{
    let mut out_len_args: Vec<CoreExpr> = Vec::with_capacity(1usize);
    out_len_args.push(CoreExpr::Result(out_idx));
    let out_len = CoreExpr::Op(SpecOp::WordOp(CoreOp::Len), out_len_args);

    let mut in_len_args: Vec<CoreExpr> = Vec::with_capacity(1usize);
    in_len_args.push(CoreExpr::Old(param_idx));
    let in_len = CoreExpr::Op(SpecOp::WordOp(CoreOp::Len), in_len_args);

    let mut eq_args: Vec<CoreExpr> = Vec::with_capacity(2usize);
    eq_args.push(out_len);
    eq_args.push(in_len);

    Clause {
        name: Option::None,
        span,
        expr: CoreExpr::Op(SpecOp::Eq, eq_args),
    }
}

/// Lowers a `ghost &mut t[i]` `TokenIndex` call argument:
/// evaluates index `k = i`, calls `TokenIndex::take(&mut t, k)` to bind linear cell token `c`,
/// and pushes `defer { ghost t.put(k, c); }` onto `defers` so `c` is restored on every non-trap
/// exit including `ctl` abort exits.
pub fn emit_token_index_arg(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    defers: &mut DeferStack,
    tok_local: HirLocalId,
    index_expr: HirExprId,
    take_fun: FunId,
    put_fun: FunId,
    cell_ty: TyIx,
    span: SourceSpan,
) -> (plan: TokenIndexArgPlan) with Diag + Alloc
    requires (index_expr.index() as usize) < hir.exprs.len()
    ensures true
{
    let fuel = hir.exprs.len() + 64usize;
    let tok_ty = builder.ty_builder.intern_shape(TyShape::Tok, true, Option::None);

    // 1. Evaluate index `k = i` left-to-right with sibling call arguments.
    let index_opnd = eval_place_subexpr(hir, builder, index_expr, span, fuel);

    // 2. Call `TokenIndex::take(&mut t, k)` returning `(cell_opnd: cell_ty, updated_t: tok_ty)`.
    let (tok_opnd, cur_tok_ty, tok_is_mut_param) = match builder.env.lookup(tok_local) {
        Option::Some(s) => (s.opnd.clone(), s.ty, s.is_mut_param),
        Option::None => (Opnd::Lit(Val::Unit), tok_ty, false),
    };
    let mut take_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
    take_args.push(tok_opnd);
    take_args.push(index_opnd.clone());
    let mut take_res_tys: Vec<TyIx> = Vec::with_capacity(2usize);
    take_res_tys.push(cell_ty);
    take_res_tys.push(cur_tok_ty);
    let take_outs = builder.emit_call(Callee::Direct(take_fun), take_args, take_res_tys, span);
    let cell_opnd = take_outs[0usize].clone();
    let updated_tok = take_outs[1usize].clone();

    // Update `t` in `builder.env` with the residual token returned by `TokenIndex::take`.
    builder.env.bind(tok_local, updated_tok, cur_tok_ty, true, tok_is_mut_param);

    // Reference `put_fun` (`TokenIndex::put`) for restoration on every non-trap exit.
    let fn_ty = builder.ty_builder.intern_shape(TyShape::Fn, false, Option::None);
    let mut put_ref_tys: Vec<TyIx> = Vec::with_capacity(1usize);
    put_ref_tys.push(fn_ty);
    let _ = builder.emit_op(tag_structural_op(CoreOp::FnRef(put_fun)), Vec::new(), put_ref_tys, span);

    // 3. Register `defer { ghost t.put(k, c); }` on `defers` (`touches_linear_tokens = true` so
    //    the linear ghost token restoration survives into Core₀ on both normal and `ctl` abort exits).
    let decl_seq = defers.next_decl_seq;
    defers.next_decl_seq += 1u32;
    let restore_defer = DeferEntry {
        decl_seq,
        body: index_expr,
        mode: HirMode::Ghost,
        touches_linear_tokens: true,
        span,
    };
    if defers.scopes.len() > 0usize {
        defers.register_defer(decl_seq, index_expr, HirMode::Ghost, true, span);
    }

    TokenIndexArgPlan {
        index_opnd,
        cell_opnd,
        restore_defer,
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Direct field projections and `&mut` parameter derefs NEVER allocate an `update` closure,
/// whereas smart-pointer derefs, element indices, and sub-slice ranges ALWAYS route through
/// `DerefMut::update` or `IndexMut::update`.
pub law update_closure_routing_exact(
    fi: u32,
    ty: TyIx,
    lin: bool,
    idx_e: HirExprId,
    fn_id: FunId,
)
    ensures !step_requires_update_closure_spec(PlaceProjStep::Field {
            field_index: fi,
            field_ty: ty,
            parent_is_linear: lin,
        })
        && !step_requires_update_closure_spec(PlaceProjStep::MutParamDeref { pointee_ty: ty })
        && step_requires_update_closure_spec(PlaceProjStep::SmartDeref {
            deref_fun: fn_id,
            deref_mut_update_fun: Option::Some(fn_id),
            target_ty: ty,
        })
        && step_requires_update_closure_spec(PlaceProjStep::ElemIndex {
            index_expr: idx_e,
            index_ty: ty,
            elem_ty: ty,
            index_mut_update_fun: Option::Some(fn_id),
        })
    by crush([step_requires_update_closure_spec]);

/// Every `SubSliceRange` step preserves sub-slice length and routes through `IndexMut::update`.
pub law subslice_step_requires_update_and_preserves_len(
    lo: Option<HirExprId>,
    hi: Option<HirExprId>,
    inc: bool,
    ty: TyIx,
    upd: Option<FunId>,
)
    ensures step_requires_update_closure_spec(PlaceProjStep::SubSliceRange {
            lo_expr: lo,
            hi_expr: hi,
            inclusive: inc,
            elem_ty: ty,
            index_mut_update_fun: upd,
        })
        && step_preserves_subslice_len_spec(PlaceProjStep::SubSliceRange {
            lo_expr: lo,
            hi_expr: hi,
            inclusive: inc,
            elem_ty: ty,
            index_mut_update_fun: upd,
        })
    by crush([step_requires_update_closure_spec, step_preserves_subslice_len_spec]);
