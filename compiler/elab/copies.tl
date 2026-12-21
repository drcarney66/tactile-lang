//! Explicit `Copy::copy(x)` insertion before consuming updates and `array::splat` lowering
//! (`compiler/elab/copies.tl`).
//!
//! Implements Core₀'s explicit-copy and consuming-update discipline:
//! - In Core₀, `CoreOp::SetField`, `CoreOp::Update`, and `CoreOp::UpdateU` **consume** their
//!   first operand slot even for non-linear `Copy` types (`pcb::blk::wf` refuses any later use
//!   of that slot in the block or on an outgoing edge).
//! - Therefore, whenever a `Copy` aggregate or array slot is still live after an update, the
//!   elaborator inserts an explicit call to `Copy::copy(&x)` (`#[lang("copy")]`) beforehand so
//!   every subsequent Core→MIR step can perform the update strictly in place without inventing
//!   copies by type shape.
//! - Fixed-array splat literals `[v; N]` lower to `CoreOp::ArrSplat(n)` when `N <= MAX_INLINE_SPLAT`
//!   (`16`), and to a direct call to `#[lang("array_splat")]` (`lang::array::splat`) when `N > 16`
//!   (`lang/array.tl`).
//! - Large fixed-array copies (`[T; N]` with `N > 16`) delegate to `#[lang("array_copy")]`
//!   (`lang::array::copy`) via `[T; N]`'s `Copy` impl; `inst` inlines small copies uniformly.

use crate::core_build::{CoreFunBuilder, CoreOpndX, ensure_tree_sorted, fun_id_for_hir_item};
use crate::resolve_ops::tag_structural_op;
use compiler::front::hir::{
    ARRAY_LEN_UNKNOWN, BuiltinAttrKind, HirArena, HirAttrKind, HirExprId, HirGenericKind, HirItemId, HirItemKind,
    HirTyId, HirType,
};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::dialect::{CoreOp, FunId, SurfTag, Tagged, TyIx, TyShape};
use ir::fun::{Callee, Opnd};
use ir::pass::Diag;
use lang::array::MAX_INLINE_SPLAT;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::{FxHasher, Hasher};
use tactics_api::attrs::simp;

// ---- Consuming-Update Copy & Splat Specifications ---------------------------------------------------

/// Maximum fixed-array length eligible for inline `CoreOp::ArrSplat(n)` (`lang::array::MAX_INLINE_SPLAT == 16`).
pub const CORE_ARR_SPLAT_CAP: u64 = 16u64;

/// Normative Core₀ consuming-update copy rule:
/// an explicit `Copy::copy` call MUST precede `op` on target slot `x` iff `op.consumes_target_slot()`
/// (`SetField`, `Update`, `UpdateU`) and `target_live_after` holds (either later in the same block
/// or on an outgoing edge).
pub open(pub) ghost fn needs_explicit_copy_spec(
    op: CoreOp,
    target_live_after: bool,
    target_is_copy: bool,
) -> bool {
    op.consumes_target_slot() && target_live_after && target_is_copy
}

/// Normative array-splat lowering rule (`lang/array.tl`):
/// `[v; len]` emits inline `CoreOp::ArrSplat(len)` iff `len <= CORE_ARR_SPLAT_CAP` (`16`);
/// larger arrays call `#[lang("array_splat")]` (`lang::array::splat`).
pub open(pub) ghost fn uses_inline_splat_spec(len: u64) -> bool {
    len <= CORE_ARR_SPLAT_CAP
}

/// Strategy selected when lowering a fixed-array splat `[v; N]` or a `Copy` duplication.
pub enum SplatPlan {
    /// Small array (`N <= 16`): inline `Tagged::new(CoreOp::ArrSplat(n), SurfTag::ArrSplat)`.
    InlineArrSplat(u32),
    /// Large array (`N > 16`): call `#[lang("array_splat")]` (`lang::array::splat::<T, N>(v)`).
    LoopCall {
        splat_fun: FunId,
        len: u64,
    },
}

impl Copy for SplatPlan {
    open(pub) fn copy(&self) -> (r: SplatPlan)
        ensures r == *self
    {
        match self {
            SplatPlan::InlineArrSplat(n) => SplatPlan::InlineArrSplat(*n),
            SplatPlan::LoopCall { splat_fun, len } => SplatPlan::LoopCall {
                splat_fun: *splat_fun,
                len: *len,
            },
        }
    }
}

impl Clone for SplatPlan {
    open(pub) fn clone(&self) -> (c: SplatPlan)
        ensures c == *self
    {
        self.copy()
    }
}

/// How an explicit `Copy::copy(x)` call is resolved at a consuming-update or duplication site.
pub enum CopyDispatch {
    /// Concrete `T: Copy` implementation: direct call to `<T as Copy>::copy` (inlined by `inst`).
    DirectCopyFn(FunId),
    /// Generic `T: Copy` parameter: indirect call through `T`'s dictionary `copy` slot.
    DictCopySlot {
        dict_opnd: CoreOpndX,
        slot_index: u32,
    },
    /// Large fixed-array `[T; N]` (`N > 16`): direct call to `#[lang("array_copy")]`.
    ArrayCopyLoop(FunId),
}

impl Drop for CopyDispatch {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CopyDispatch::DictCopySlot { dict_opnd, slot_index: _ } => {
                let _ = dict_opnd;
            }
            CopyDispatch::DirectCopyFn(_) | CopyDispatch::ArrayCopyLoop(_) => {}
        }
    }
}

/// Target operand prepared for a consuming `SetField`, `Update`, or `UpdateU` instruction.
pub struct PreparedUpdateTarget {
    /// Operand passed as argument 0 to the consuming update op (either the original slot if dead
    /// afterwards, or the fresh output of an inserted `Copy::copy` call).
    pub target_opnd: CoreOpndX,
    /// True iff an explicit `Copy::copy` call was emitted before the consuming update.
    pub copied: bool,
}

impl Drop for PreparedUpdateTarget {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PreparedUpdateTarget { target_opnd, copied: _ } = self;
        let _ = target_opnd;
    }
}

// ---- Explicit Copy & Splat Lowering Routines --------------------------------------------------------

/// Pure decision function matching `uses_inline_splat_spec` for `[v; len]`.
pub open(pub) fn choose_splat_plan(len: u64, lang_array_splat: FunId) -> (plan: SplatPlan)
    ensures match plan {
        SplatPlan::InlineArrSplat(n) => uses_inline_splat_spec(len) && (n as u64) == len,
        SplatPlan::LoopCall { splat_fun, len: l } => !uses_inline_splat_spec(len)
            && splat_fun == lang_array_splat
            && l == len,
    }
{
    if len <= CORE_ARR_SPLAT_CAP {
        SplatPlan::InlineArrSplat(u32::truncate(len))
    } else {
        SplatPlan::LoopCall { splat_fun: lang_array_splat, len }
    }
}

/// Whether HIR item `item_id` carries `#[lang("copy")]`.
fn item_is_lang_copy(hir: &HirArena, item_id: HirItemId) -> bool {
    if (item_id.index() as usize) >= hir.items.len() {
        return false;
    }
    let item = hir.item(item_id);
    for i in 0usize..item.attrs.len() {
        let aid = item.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attr(aid).kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Lang, key: Option::Some(k), adds: _ } => {
                    if k.as_str() == "copy" {
                        return true;
                    }
                }
                _ => {}
            }
        }
    }
    false
}

/// Computes a deterministic `FunId` for a primitive/structural `Copy::copy` helper on `hir_ty`.
fn synth_copy_fun_id(hir_ty: HirTyId) -> FunId {
    let raw = FxHasher::new()
        .write(b"tactile.lang.copy")
        .write_u32(hir_ty.index())
        .finish();
    FunId::from_raw(raw)
}

/// Finds a concrete `impl Copy for S` method `FunId` for ADT `adt_item`, if present in `hir`.
fn find_adt_copy_impl_fun(hir: &HirArena, adt_item: HirItemId) -> Option<FunId> with Alloc {
    for i in 0usize..hir.items.len() {
        match &hir.items[i].kind {
            HirItemKind::Impl { trait_item: Option::Some(tr), self_ty, members, .. } => {
                if !item_is_lang_copy(hir, *tr) {
                    continue;
                }
                if (self_ty.index() as usize) < hir.types.len() {
                    let matches_adt: bool = match hir.ty(*self_ty) {
                        HirType::Adt { item, args: _ } => *item == adt_item,
                        _ => false,
                    };
                    if matches_adt {
                        for m_i in 0usize..members.len() {
                            let mid = members[m_i];
                            if (mid.index() as usize) < hir.items.len() {
                                match &hir.item(mid).kind {
                                    HirItemKind::Fn { .. } => {
                                        return Option::Some(fun_id_for_hir_item(hir, mid));
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if (adt_item.index() as usize) < hir.items.len() {
                            return Option::Some(fun_id_for_hir_item(hir, adt_item));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Option::None
}

/// Depth-bounded copyability check for resolving `CopyDispatch`.
fn resolve_copy_dispatch_bounded(
    hir: &HirArena,
    hir_ty: HirTyId,
    lang_array_copy: FunId,
    fuel: u32,
) -> Option<CopyDispatch> with Alloc
    requires (hir_ty.index() as usize) < hir.types.len()
    decreases fuel
{
    if fuel == 0u32 || hir.is_ty_linear(hir_ty) {
        return Option::None;
    }
    match hir.ty(hir_ty) {
        HirType::Int(_)
        | HirType::Bool
        | HirType::Char
        | HirType::Unit
        | HirType::Never
        | HirType::RawPtr { .. }
        | HirType::Ref { .. }
        | HirType::GhostFn { .. } => Option::Some(CopyDispatch::DirectCopyFn(synth_copy_fun_id(hir_ty))),
        HirType::Array { elem, len } => {
            if (elem.index() as usize) >= hir.types.len() || *len == ARRAY_LEN_UNKNOWN {
                return Option::None;
            }
            if resolve_copy_dispatch_bounded(hir, *elem, lang_array_copy, fuel - 1u32).is_none() {
                return Option::None;
            }
            if *len > CORE_ARR_SPLAT_CAP {
                Option::Some(CopyDispatch::ArrayCopyLoop(lang_array_copy))
            } else {
                Option::Some(CopyDispatch::DirectCopyFn(synth_copy_fun_id(hir_ty)))
            }
        }
        HirType::Tuple(elems) => {
            for i in 0usize..elems.len() {
                let ety = elems[i];
                if (ety.index() as usize) >= hir.types.len() {
                    return Option::None;
                }
                if resolve_copy_dispatch_bounded(hir, ety, lang_array_copy, fuel - 1u32).is_none() {
                    return Option::None;
                }
            }
            Option::Some(CopyDispatch::DirectCopyFn(synth_copy_fun_id(hir_ty)))
        }
        HirType::GenericParam(gid) => {
            if (gid.index() as usize) < hir.generics.len() {
                match &hir.generics[gid.index() as usize].kind {
                    HirGenericKind::Type { is_sized: _, is_discard, trait_bounds } => {
                        if !(*is_discard) {
                            return Option::None;
                        }
                        for i in 0usize..trait_bounds.len() {
                            if item_is_lang_copy(hir, trait_bounds[i]) {
                                return Option::Some(CopyDispatch::DictCopySlot {
                                    dict_opnd: Opnd::Param(gid.index()),
                                    slot_index: 0u32,
                                });
                            }
                        }
                        Option::None
                    }
                    _ => Option::None,
                }
            } else {
                Option::None
            }
        }
        HirType::Adt { item, args: _ } => match find_adt_copy_impl_fun(hir, *item) {
            Option::Some(fid) => Option::Some(CopyDispatch::DirectCopyFn(fid)),
            Option::None => Option::None,
        },
        HirType::MutRef(_)
        | HirType::Slice(_)
        | HirType::Str
        | HirType::Closure { .. }
        | HirType::AssocType { .. }
        | HirType::Proof(_)
        | HirType::Prop
        | HirType::Error => Option::None,
    }
}

/// Finds or allocates `TyShape::Fn` in `builder.ty_builder.types` without requiring a table precondition.
fn get_or_push_fn_ty(builder: &mut CoreFunBuilder) -> TyIx with Alloc {
    for i in 0usize..builder.ty_builder.types.len() {
        if builder.ty_builder.types.slots[i] == TyShape::Fn {
            return TyIx::new(u32::truncate(i));
        }
    }
    let idx = builder.ty_builder.types.push(TyShape::Fn);
    TyIx::new(u32::truncate(idx))
}

/// Resolves the `CopyDispatch` (`DirectCopyFn`, `DictCopySlot`, or `ArrayCopyLoop`) for type
/// `hir_ty` using `#[lang("copy")]` and `#[lang("array_copy")]` (never inspecting type shape
/// below Core).
pub fn resolve_copy_dispatch(
    hir: &HirArena,
    hir_ty: HirTyId,
    lang_array_copy: FunId,
) -> (dispatch: Option<CopyDispatch>) with Diag + Alloc
    requires (hir_ty.index() as usize) < hir.types.len()
    ensures true
{
    resolve_copy_dispatch_bounded(hir, hir_ty, lang_array_copy, 64u32)
}

/// Emits an explicit `Copy::copy(src)` call into `builder` according to `dispatch` and returns
/// the fresh duplicated `CoreOpndX` of type `ty`.
pub fn emit_explicit_copy(
    builder: &mut CoreFunBuilder,
    src: CoreOpndX,
    ty: TyIx,
    dispatch: CopyDispatch,
    span: SourceSpan,
) -> (dup: CoreOpndX) with Alloc
    ensures true
{
    ensure_tree_sorted(&mut builder.sites);
    match dispatch {
        CopyDispatch::DirectCopyFn(fun_id) | CopyDispatch::ArrayCopyLoop(fun_id) => {
            let outs = builder.emit_call(
                Callee::Direct(fun_id),
                Vec::from([src]),
                Vec::from([ty]),
                span,
            );
            outs[0usize].clone()
        }
        CopyDispatch::DictCopySlot { dict_opnd, slot_index } => {
            let fn_ty = get_or_push_fn_ty(builder);
            let fn_outs = builder.emit_op(
                tag_structural_op(CoreOp::Get(slot_index)),
                Vec::from([dict_opnd]),
                Vec::from([fn_ty]),
                span.copy(),
            );
            let call_outs = builder.emit_call_ind(
                fn_outs[0usize].clone(),
                Vec::from([src]),
                Vec::from([ty]),
                span,
            );
            call_outs[0usize].clone()
        }
    }
}

/// Prepares target operand `src` for a consuming `SetField`, `Update`, or `UpdateU` op:
/// - if `target_live_after` is `false`, passes `src` straight through (consumed in place);
/// - if `target_live_after` is `true`, inserts an explicit `Copy::copy(src)` call via `dispatch`
///   and returns the fresh copy as the consumed operand so `src` remains valid for later uses.
pub fn prepare_consuming_update_target(
    builder: &mut CoreFunBuilder,
    op: CoreOp,
    src: CoreOpndX,
    ty: TyIx,
    target_live_after: bool,
    dispatch: Option<CopyDispatch>,
    span: SourceSpan,
) -> (prep: PreparedUpdateTarget) with Diag + Alloc
    requires op.consumes_target_slot()
    ensures prep.copied <==> (target_live_after && dispatch.is_some())
{
    let _ = op;
    if !target_live_after {
        return PreparedUpdateTarget {
            target_opnd: src,
            copied: false,
        };
    }
    match dispatch {
        Option::Some(d) => {
            let dup = emit_explicit_copy(builder, src, ty, d, span);
            PreparedUpdateTarget {
                target_opnd: dup,
                copied: true,
            }
        }
        Option::None => {
            Diag::report(Diagnostic {
                code: String::from_str("consuming-update-live-non-copy"),
                severity: DiagSeverity::Error,
                message: String::from_str("consuming update target remains live after update without a `Copy` impl"),
                span: Option::Some(span),
                obligation: Option::None,
                help: Option::Some(String::from_str("implement `Copy` or consume the binding as its last use")),
            });
            PreparedUpdateTarget {
                target_opnd: src,
                copied: false,
            }
        }
    }
}

/// Lowers a fixed-array splat literal `[val; len]` into either `CoreOp::ArrSplat(len)` (when
/// `len <= 16`) or a call to `#[lang("array_splat")]` (`lang::array::splat`) above the cap.
pub fn emit_array_splat(
    builder: &mut CoreFunBuilder,
    elem_val: CoreOpndX,
    arr_ty: TyIx,
    len: u64,
    lang_array_splat: FunId,
    span: SourceSpan,
) -> (arr_opnd: CoreOpndX) with Alloc
    ensures true
{
    ensure_tree_sorted(&mut builder.sites);
    match choose_splat_plan(len, lang_array_splat) {
        SplatPlan::InlineArrSplat(n) => {
            let outs = builder.emit_op(
                tag_structural_op(CoreOp::ArrSplat(n)),
                Vec::from([elem_val]),
                Vec::from([arr_ty]),
                span,
            );
            outs[0usize].clone()
        }
        SplatPlan::LoopCall { splat_fun, len: _ } => {
            let outs = builder.emit_call(
                Callee::Direct(splat_fun),
                Vec::from([elem_val]),
                Vec::from([arr_ty]),
                span,
            );
            outs[0usize].clone()
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Non-consuming operations (`Get`, `Index`, `Len`, arithmetic, etc.) never require an explicit
/// pre-update `Copy::copy` insertion under `needs_explicit_copy_spec`.
pub law non_consuming_op_needs_no_copy(op: CoreOp, live_after: bool, is_copy: bool)
    requires !op.consumes_target_slot()
    ensures !needs_explicit_copy_spec(op, live_after, is_copy)
    by crush([needs_explicit_copy_spec]);

/// Every consuming update (`SetField`, `Update`, `UpdateU`) on a live `Copy` slot requires an
/// explicit pre-update `Copy::copy` call.
pub law consuming_update_of_live_copy_inserts_copy(field_idx: u32, pk: ir::dialect::PrimKey)
    ensures needs_explicit_copy_spec(CoreOp::SetField(field_idx), true, true)
        && needs_explicit_copy_spec(CoreOp::Update, true, true)
        && needs_explicit_copy_spec(CoreOp::UpdateU(pk), true, true)
    by crush([needs_explicit_copy_spec, CoreOp::consumes_target_slot]);

/// Inline `CoreOp::ArrSplat` is strictly capped at `MAX_INLINE_SPLAT` (`16`); `len == 17` always
/// routes through `lang::array::splat`.
pub law arr_splat_cap_matches_lang()
    ensures CORE_ARR_SPLAT_CAP == (MAX_INLINE_SPLAT as u64)
        && uses_inline_splat_spec(16u64)
        && !uses_inline_splat_spec(17u64)
    by crush([uses_inline_splat_spec]);
