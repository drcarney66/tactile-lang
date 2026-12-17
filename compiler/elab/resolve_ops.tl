//! Surface-operator tagging, `PrimKey` verification, constant-fold re-verification, and
//! `#[ext_op(def)]` resolution (`compiler/elab/resolve_ops.tl`).
//!
//! Implements the trusted surface-to-Core₀ operation tagging boundary:
//! - Bridges `tcb::spec::tags::{SurfTag, OperandTy, resolve_tag, wf_const_fold_ok}` (the trusted
//!   Specification table) and `ir::dialect::{Tagged, CoreOp, SurfTag, PrimKey}` (the Core₀
//!   executable mirror quoted to `pcb::corelang::ops::Tagged` and checked by `pcb::blk::wf`).
//! - Guarantees that implicit surface operators (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, unary `-`,
//!   `[]`, `[] =`, `&[a..b]`, and lossless `as`) NEVER elaborate to `CoreOp::Wrap`, `CoreOp::Trunc`,
//!   `CoreOp::IndexU`, or `CoreOp::UpdateU`.
//! - Re-verifies constant-folded `/`, `%`, `<<`, `>>` against `tcb::spec::tags::wf_const_fold_ok`
//!   so `pcb::blk::wf` accepts every folded `CoreOp::Wrap` literal.
//! - Resolves calls to `#[ext_op(def)]` bodiless functions to `Tagged::new(CoreOp::Ext(k),
//!   SurfTag::ExtCall(k))` where `k = OpKey::from_raw(hash(def))` and registers `(k, ExtRef)` in
//!   `FunSpec.exts`.

use compiler::front::hir::{
    BuiltinAttrKind, HirArena, HirAttrKind, HirBinOp, HirExprId, HirItemId, HirItemKind, HirMode,
    HirTyId, HirType, HirUnOp, IntKind,
};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::dialect::{
    Bin, CmpRel, CoreOp, ExtRef, OpKey, PrimKey, Sg, SurfTag, Tagged, TokPrim, TyIx, W,
};
use ir::pass::Diag;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Prop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher};
use tactics_api::attrs::simp;
use tcb::spec::prims::{PrimKey as TcbPrimKey, PrimSafety, prim_safety, prim_safety_eq};
use tcb::spec::tags::{
    OperandTy, SurfTag as TcbSurfTag, is_explicit_wrapping_or_unchecked_tag,
    is_implicit_surface_tag, is_lossless_as_pair, resolve_tag, wf_const_fold_ok,
};
use term::names::{Name, NameComponent};

// ---- Scalar Width, Signedness & `OperandTy` Conversions ---------------------------------------------

/// Maps a machine `OperandTy` to its Core signless word width `W` (`Option::None` for
/// non-machine-integer operand types).
pub open(pub) fn operand_ty_width(ty: &OperandTy) -> (w: Option<W>)
    ensures w.is_some() <==> (match ty {
        OperandTy::U8 | OperandTy::U16 | OperandTy::U32 | OperandTy::U64 | OperandTy::Usize
        | OperandTy::I8 | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize => true,
        _ => false,
    })
{
    match ty {
        OperandTy::U8 | OperandTy::I8 => Option::Some(W::W8),
        OperandTy::U16 | OperandTy::I16 => Option::Some(W::W16),
        OperandTy::U32 | OperandTy::I32 => Option::Some(W::W32),
        OperandTy::U64 | OperandTy::Usize | OperandTy::I64 | OperandTy::Isize => Option::Some(W::W64),
        _ => Option::None,
    }
}

/// Maps a scalar `OperandTy` (including `Bool` and `Char` for widening/narrowing/comparison)
/// to its Core storage width `W`.
pub open(pub) fn scalar_operand_width(ty: &OperandTy) -> (w: Option<W>)
    ensures match ty {
        OperandTy::Bool => w == Option::Some(W::W8),
        OperandTy::Char => w == Option::Some(W::W32),
        _ => w == operand_ty_width(ty),
    }
{
    match ty {
        OperandTy::Bool => Option::Some(W::W8),
        OperandTy::Char => Option::Some(W::W32),
        _ => operand_ty_width(ty),
    }
}

/// Maps a `OperandTy` to its Core signedness `Sg` (`Sg::S` for `I8..Isize`, `Sg::U` otherwise).
pub open(pub) fn operand_ty_signedness(ty: &OperandTy) -> (sg: Sg)
    ensures sg == (match ty {
        OperandTy::I8 | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize => Sg::S,
        _ => Sg::U,
    })
{
    match ty {
        OperandTy::I8 | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize => Sg::S,
        _ => Sg::U,
    }
}

/// Maps an HIR `IntKind` to its Core `(Sg, W)` pair (`Option::None` for ghost `Nat` and `Int`).
pub open(pub) fn int_kind_to_core(kind: IntKind) -> (pair: Option<(Sg, W)>)
    ensures pair.is_some() <==> kind.is_machine()
{
    match kind {
        IntKind::U8 => Option::Some((Sg::U, W::W8)),
        IntKind::U16 => Option::Some((Sg::U, W::W16)),
        IntKind::U32 => Option::Some((Sg::U, W::W32)),
        IntKind::U64 | IntKind::Usize => Option::Some((Sg::U, W::W64)),
        IntKind::I8 => Option::Some((Sg::S, W::W8)),
        IntKind::I16 => Option::Some((Sg::S, W::W16)),
        IntKind::I32 => Option::Some((Sg::S, W::W32)),
        IntKind::I64 | IntKind::Isize => Option::Some((Sg::S, W::W64)),
        IntKind::Nat | IntKind::Int => Option::None,
    }
}

/// Maps an HIR `HirType` to its `OperandTy` when the type participates in operator tagging.
pub open(pub) fn hir_type_to_operand_ty(ty: &HirType) -> (op: Option<OperandTy>)
    ensures match ty {
        HirType::Bool => op == Option::Some(OperandTy::Bool),
        HirType::Char => op == Option::Some(OperandTy::Char),
        HirType::Str => op == Option::Some(OperandTy::Str),
        HirType::Slice(_) => op == Option::Some(OperandTy::Slice),
        HirType::Array { .. } => op == Option::Some(OperandTy::Array),
        _ => true,
    }
{
    match ty {
        HirType::Int(k) => k.to_operand_ty(),
        HirType::Bool => Option::Some(OperandTy::Bool),
        HirType::Char => Option::Some(OperandTy::Char),
        HirType::Str => Option::Some(OperandTy::Str),
        HirType::Slice(_) => Option::Some(OperandTy::Slice),
        HirType::Array { elem: _, len: _ } => Option::Some(OperandTy::Array),
        _ => Option::None,
    }
}

// ---- Normative `(TcbSurfTag, OperandTy) -> Option<Tagged>` Specification ------------------------

/// Normative Core₀ operation classification: whether `op` is a wrapping, truncating, or
/// unchecked-index operation that an implicit surface form is forbidden to emit.
pub open(pub) ghost fn core_op_is_wrapping_or_unchecked(op: CoreOp) -> bool {
    match op {
        CoreOp::Wrap(Bin::And | Bin::Or | Bin::Xor, _, _) => false,
        CoreOp::Wrap(_, _, _)
        | CoreOp::Trunc(_, _, _)
        | CoreOp::IndexU(_)
        | CoreOp::UpdateU(_) => true,
        _ => false,
    }
}

/// Normative specification translating a validated `(tag: TcbSurfTag, ty: OperandTy)` pair
/// into its unique Core₀ `Tagged { op, tag }` instruction payload.
///
/// Every `Option::Some(t)` entry is gated on `tcb::spec::tags::resolve_tag(&tag, &ty).is_some()`,
/// guaranteeing 1-to-1 consistency with the trusted table.
pub open(pub) ghost fn resolve_surface_op_spec(tag: TcbSurfTag, ty: OperandTy) -> Option<Tagged> {
    if resolve_tag(&tag, &ty).is_none() {
        Option::None
    } else {
        let sg: Sg = operand_ty_signedness(&ty);
        match tag {
        // 1. Implicit checked arithmetic & shifts -> CoreOp::Chk + SurfTag::OpArith:
        TcbSurfTag::Add => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Add, sg, w), SurfTag::OpArith(Bin::Add, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Sub => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Sub, sg, w), SurfTag::OpArith(Bin::Sub, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Mul => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Mul, sg, w), SurfTag::OpArith(Bin::Mul, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Div => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Div, sg, w), SurfTag::OpArith(Bin::Div, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Rem => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Rem, sg, w), SurfTag::OpArith(Bin::Rem, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Shl => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Shl, sg, w), SurfTag::OpArith(Bin::Shl, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Shr => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Shr, sg, w), SurfTag::OpArith(Bin::Shr, sg))),
            Option::None => Option::None,
        }
        // Unary checked negation `-x` elaborates as `0 - x` via checked subtraction on signed widths:
        TcbSurfTag::Neg => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Sub, Sg::S, w), SurfTag::OpArith(Bin::Sub, Sg::S))),
            Option::None => Option::None,
        }
        // 2. Total bitwise & logical operators:
        TcbSurfTag::BitAnd => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::And, w, PrimKey::Bitwise(Bin::And, w)),
                SurfTag::OpBitwise(Bin::And),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::BitOr => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Or, w, PrimKey::Bitwise(Bin::Or, w)),
                SurfTag::OpBitwise(Bin::Or),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::BitXor => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Xor, w, PrimKey::Bitwise(Bin::Xor, w)),
                SurfTag::OpBitwise(Bin::Xor),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::Not => match ty {
            OperandTy::Bool => Option::Some(Tagged::new(CoreOp::BNot, SurfTag::OpBoolNot)),
            _ => match operand_ty_width(&ty) {
                Option::Some(w) => Option::Some(Tagged::new(CoreOp::Not(w), SurfTag::OpBitNot)),
                Option::None => Option::None,
            },
        }
        // 3. Total comparisons:
        TcbSurfTag::Eq => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Eq, sg, w), SurfTag::OpCmp(CmpRel::Eq, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Ne => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Ne, sg, w), SurfTag::OpCmp(CmpRel::Ne, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Lt => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Lt, sg, w), SurfTag::OpCmp(CmpRel::Lt, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Le => match scalar_operand_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Le, sg, w), SurfTag::OpCmp(CmpRel::Le, sg))),
            Option::None => Option::None,
        }
        // 4. Implicit checked indexing & sub-slicing:
        TcbSurfTag::Index => Option::Some(Tagged::new(CoreOp::Index, SurfTag::SubscriptIdx)),
        TcbSurfTag::IndexUpdate => Option::Some(Tagged::new(CoreOp::Update, SurfTag::SubscriptUpd)),
        TcbSurfTag::SubSlice => Option::Some(Tagged::new(CoreOp::SubSlice, SurfTag::RangeSubSlice)),
        // 5. Lossless `as` widening casts (gated by `is_lossless_as_pair` via `resolve_tag`):
        TcbSurfTag::As(dst) => match (scalar_operand_width(&ty), scalar_operand_width(&dst)) {
            (Option::Some(w_from), Option::Some(w_to)) => Option::Some(Tagged::new(
                CoreOp::Widen(sg, w_from, w_to),
                SurfTag::CastAs(sg, w_to),
            )),
            _ => Option::None,
        }
        // 6. Explicit checked narrowing `T::narrow(x)`:
        TcbSurfTag::Narrow(dst) => match (scalar_operand_width(&ty), scalar_operand_width(&dst)) {
            (Option::Some(w_from), Option::Some(w_to)) => {
                let dst_sg: Sg = operand_ty_signedness(&dst);
                Option::Some(Tagged::new(
                    CoreOp::Narrow(sg, w_from, dst_sg, w_to),
                    SurfTag::MethodNarrow(sg, dst_sg, w_to),
                ))
            }
            _ => Option::None,
        }
        // 7. Explicit wrapping arithmetic & shifts:
        TcbSurfTag::WrappingAdd => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Add, w, PrimKey::ArithWrap(Bin::Add, sg, w)),
                SurfTag::MethodWrap(Bin::Add, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingSub => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, sg, w)),
                SurfTag::MethodWrap(Bin::Sub, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingMul => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Mul, w, PrimKey::ArithWrap(Bin::Mul, sg, w)),
                SurfTag::MethodWrap(Bin::Mul, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingDiv => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Div, w, PrimKey::ArithWrap(Bin::Div, sg, w)),
                SurfTag::MethodWrap(Bin::Div, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingRem => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Rem, w, PrimKey::ArithWrap(Bin::Rem, sg, w)),
                SurfTag::MethodWrap(Bin::Rem, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingShl => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Shl, w, PrimKey::ArithWrap(Bin::Shl, sg, w)),
                SurfTag::MethodWrap(Bin::Shl, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingShr => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Shr, w, PrimKey::ArithWrap(Bin::Shr, sg, w)),
                SurfTag::MethodWrap(Bin::Shr, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingNeg => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, sg, w)),
                SurfTag::MethodWrap(Bin::Sub, sg),
            )),
            Option::None => Option::None,
        }
        // 8. Explicit truncation, same-width sign reinterpretation, and unchecked slice ops:
        TcbSurfTag::Truncate(dst) => match (operand_ty_width(&ty), operand_ty_width(&dst)) {
            (Option::Some(w_from), Option::Some(w_to)) => Option::Some(Tagged::new(
                CoreOp::Trunc(w_from, w_to, PrimKey::Trunc(w_from, w_to)),
                SurfTag::MethodTrunc(w_to),
            )),
            _ => Option::None,
        }
        TcbSurfTag::CastSigned | TcbSurfTag::CastUnsigned => match operand_ty_width(&ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Trunc(w, w, PrimKey::Trunc(w, w)),
                SurfTag::MethodTrunc(w),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::GetUnchecked => Option::Some(Tagged::new(
            CoreOp::IndexU(PrimKey::IdxUnchecked),
            SurfTag::MethodGetUnchecked,
        )),
        TcbSurfTag::UpdateUnchecked => Option::Some(Tagged::new(
            CoreOp::UpdateU(PrimKey::UpdUnchecked),
            SurfTag::MethodSetUnchecked,
        )),
        TcbSurfTag::SubSliceUnchecked => Option::Some(Tagged::new(
            CoreOp::SubSlice,
            SurfTag::RangeSubSlice,
        )),
        }
    }
}

/// Normative constant-fold specification for `/`, `%`, `<<`, and `>>` with a known literal
/// right-hand operand `rhs_lit`: permitted ONLY when `tcb::spec::tags::wf_const_fold_ok` holds.
pub open(pub) ghost fn resolve_folded_arith_spec(
    tag: TcbSurfTag,
    ty: OperandTy,
    rhs_lit: u64,
) -> Option<Tagged> {
    if !wf_const_fold_ok(&tag, &ty, rhs_lit) {
        Option::None
    } else {
        match operand_ty_width(&ty) {
            Option::None => Option::None,
            Option::Some(w) => {
                let sg: Sg = operand_ty_signedness(&ty);
                match tag {
                    TcbSurfTag::Div => Option::Some(Tagged::new(
                        CoreOp::Wrap(Bin::Div, w, PrimKey::ArithFolded(Bin::Div, sg, w)),
                        SurfTag::FoldedArith(Bin::Div, sg),
                    )),
                    TcbSurfTag::Rem => Option::Some(Tagged::new(
                        CoreOp::Wrap(Bin::Rem, w, PrimKey::ArithFolded(Bin::Rem, sg, w)),
                        SurfTag::FoldedArith(Bin::Rem, sg),
                    )),
                    TcbSurfTag::Shl => Option::Some(Tagged::new(
                        CoreOp::Wrap(Bin::Shl, w, PrimKey::ArithFolded(Bin::Shl, sg, w)),
                        SurfTag::FoldedArith(Bin::Shl, sg),
                    )),
                    TcbSurfTag::Shr => Option::Some(Tagged::new(
                        CoreOp::Wrap(Bin::Shr, w, PrimKey::ArithFolded(Bin::Shr, sg, w)),
                        SurfTag::FoldedArith(Bin::Shr, sg),
                    )),
                    _ => Option::None,
                }
            }
        }
    }
}

/// Normative specification for a userland `#[ext_op(def)]` call.
pub open(pub) ghost fn resolve_ext_op_spec(key: OpKey) -> Tagged {
    Tagged::new(CoreOp::Ext(key), SurfTag::ExtCall(key))
}

// ---- Executable Resolver & HIR Operator Tagging -------------------------------------------------

/// Result of resolving an `#[ext_op(def)]` declaration for Core₀ emission and `FunSpec.exts`
/// registration.
pub struct ExtOpBinding {
    /// Original bodiless `#[ext_op(def)]` item in `HirArena`.
    pub decl_item: HirItemId,
    /// Backing `pub open(pub) ghost fn def` item referenced by `#[ext_op(def)]`.
    pub def_item: HirItemId,
    /// Content-addressed 64-bit `OpKey` (`hash(def)`).
    pub op_key: OpKey,
    /// Kernel constant reference stored in `FunSpec.exts` (`OpKey -> ExtRef`).
    pub ext_ref: ExtRef,
    /// Canonical display path printed by `tlc show --core` as `ext <def_path>(..)` (excluded from hashes).
    pub def_path: String,
}

impl Drop for ExtOpBinding {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExtOpBinding { decl_item: _, def_item: _, op_key: _, ext_ref: _, def_path } = self;
        let _ = def_path;
    }
}

/// Resolved Core₀ instruction tag together with whether it requires a numbered `@site` entry
/// in `FunArena.sites` and whether operand ordering is flipped (for `>` / `>=` lowering to `<` / `<=`).
pub struct ResolvedCoreOp {
    /// Surface-tagged Core₀ operation verified against `tcb::spec::tags`.
    pub tagged: Tagged,
    /// Optional Core₀ `PrimKey` (`ir::dialect::PrimKey`) when derived from `tcb::spec::tags::resolve_tag`.
    pub prim_key: Option<PrimKey>,
    /// True iff `tagged.op.may_trap()` requires a numbered `@site` entry in `FunArena.sites`.
    pub needs_site: bool,
    /// True when surface `a > b` / `a >= b` was canonicalized to `b < a` / `b <= a`.
    pub swap_operands: bool,
}

impl Copy for ResolvedCoreOp {
    open(pub) fn copy(&self) -> (r: ResolvedCoreOp)
        ensures r == *self
    {
        ResolvedCoreOp {
            tagged: self.tagged,
            prim_key: self.prim_key,
            needs_site: self.needs_site,
            swap_operands: self.swap_operands,
        }
    }
}

impl Clone for ResolvedCoreOp {
    open(pub) fn clone(&self) -> (c: ResolvedCoreOp)
        ensures c == *self
    {
        self.copy()
    }
}

/// Copies a `OperandTy` by value (since `tcb::spec::tags::OperandTy` lives in zero-dep TCB).
fn copy_operand_ty(ty: &OperandTy) -> (r: OperandTy)
    ensures r == *ty
{
    match ty {
        OperandTy::U8 => OperandTy::U8,
        OperandTy::U16 => OperandTy::U16,
        OperandTy::U32 => OperandTy::U32,
        OperandTy::U64 => OperandTy::U64,
        OperandTy::Usize => OperandTy::Usize,
        OperandTy::I8 => OperandTy::I8,
        OperandTy::I16 => OperandTy::I16,
        OperandTy::I32 => OperandTy::I32,
        OperandTy::I64 => OperandTy::I64,
        OperandTy::Isize => OperandTy::Isize,
        OperandTy::Bool => OperandTy::Bool,
        OperandTy::Char => OperandTy::Char,
        OperandTy::Slice => OperandTy::Slice,
        OperandTy::Array => OperandTy::Array,
        OperandTy::Str => OperandTy::Str,
    }
}

/// Copies a `tcb::spec::tags::SurfTag` by value.
pub(crate) fn copy_tcb_surf_tag(tag: &TcbSurfTag) -> (r: TcbSurfTag)
    ensures r == *tag
{
    match tag {
        TcbSurfTag::Add => TcbSurfTag::Add,
        TcbSurfTag::Sub => TcbSurfTag::Sub,
        TcbSurfTag::Mul => TcbSurfTag::Mul,
        TcbSurfTag::Div => TcbSurfTag::Div,
        TcbSurfTag::Rem => TcbSurfTag::Rem,
        TcbSurfTag::Shl => TcbSurfTag::Shl,
        TcbSurfTag::Shr => TcbSurfTag::Shr,
        TcbSurfTag::Neg => TcbSurfTag::Neg,
        TcbSurfTag::BitAnd => TcbSurfTag::BitAnd,
        TcbSurfTag::BitOr => TcbSurfTag::BitOr,
        TcbSurfTag::BitXor => TcbSurfTag::BitXor,
        TcbSurfTag::Not => TcbSurfTag::Not,
        TcbSurfTag::Eq => TcbSurfTag::Eq,
        TcbSurfTag::Ne => TcbSurfTag::Ne,
        TcbSurfTag::Lt => TcbSurfTag::Lt,
        TcbSurfTag::Le => TcbSurfTag::Le,
        TcbSurfTag::Index => TcbSurfTag::Index,
        TcbSurfTag::IndexUpdate => TcbSurfTag::IndexUpdate,
        TcbSurfTag::SubSlice => TcbSurfTag::SubSlice,
        TcbSurfTag::As(dst) => TcbSurfTag::As(copy_operand_ty(dst)),
        TcbSurfTag::Narrow(dst) => TcbSurfTag::Narrow(copy_operand_ty(dst)),
        TcbSurfTag::WrappingAdd => TcbSurfTag::WrappingAdd,
        TcbSurfTag::WrappingSub => TcbSurfTag::WrappingSub,
        TcbSurfTag::WrappingMul => TcbSurfTag::WrappingMul,
        TcbSurfTag::WrappingDiv => TcbSurfTag::WrappingDiv,
        TcbSurfTag::WrappingRem => TcbSurfTag::WrappingRem,
        TcbSurfTag::WrappingShl => TcbSurfTag::WrappingShl,
        TcbSurfTag::WrappingShr => TcbSurfTag::WrappingShr,
        TcbSurfTag::WrappingNeg => TcbSurfTag::WrappingNeg,
        TcbSurfTag::Truncate(dst) => TcbSurfTag::Truncate(copy_operand_ty(dst)),
        TcbSurfTag::CastSigned => TcbSurfTag::CastSigned,
        TcbSurfTag::CastUnsigned => TcbSurfTag::CastUnsigned,
        TcbSurfTag::GetUnchecked => TcbSurfTag::GetUnchecked,
        TcbSurfTag::UpdateUnchecked => TcbSurfTag::UpdateUnchecked,
        TcbSurfTag::SubSliceUnchecked => TcbSurfTag::SubSliceUnchecked,
    }
}

/// Derives the canonical Core₀ `PrimKey` associated with a resolved `CoreOp`.
fn core_op_prim_key(op: CoreOp) -> Option<PrimKey> {
    match op {
        CoreOp::Chk(b, sg, w) => Option::Some(PrimKey::ArithChk(b, sg, w)),
        CoreOp::Wrap(_, _, pk) => Option::Some(pk),
        CoreOp::Cmp(rel, sg, w) => Option::Some(PrimKey::Cmp(rel, sg, w)),
        CoreOp::Widen(sg, w_from, w_to) => Option::Some(PrimKey::Widen(sg, w_from, w_to)),
        CoreOp::Trunc(_, _, pk) => Option::Some(pk),
        CoreOp::Narrow(s_from, w_from, s_to, w_to) => {
            Option::Some(PrimKey::Narrow(s_from, w_from, s_to, w_to))
        }
        CoreOp::Not(w) => Option::Some(PrimKey::BitNot(w)),
        CoreOp::BNot => Option::Some(PrimKey::BoolNot),
        CoreOp::Select => Option::Some(PrimKey::Select),
        CoreOp::Make(_, _) => Option::Some(PrimKey::AggMake),
        CoreOp::Get(_) => Option::Some(PrimKey::AggGet),
        CoreOp::Take(_) => Option::Some(PrimKey::AggTake),
        CoreOp::Tag => Option::Some(PrimKey::AggTag),
        CoreOp::SetField(_) => Option::Some(PrimKey::AggSetField),
        CoreOp::ArrSplat(_) => Option::Some(PrimKey::ArrSplat),
        CoreOp::Index => Option::Some(PrimKey::IdxChk),
        CoreOp::Update => Option::Some(PrimKey::UpdChk),
        CoreOp::IndexU(pk) => Option::Some(pk),
        CoreOp::UpdateU(pk) => Option::Some(pk),
        CoreOp::Len => Option::Some(PrimKey::SliceLen),
        CoreOp::SubSlice => Option::Some(PrimKey::SubSlice),
        CoreOp::Load(_) => Option::Some(PrimKey::PtrLoad),
        CoreOp::Store(_) => Option::Some(PrimKey::PtrStore),
        CoreOp::PtrAdd(_) => Option::Some(PrimKey::PtrAdd),
        CoreOp::TokOp(tp) => Option::Some(PrimKey::TokManip(tp)),
        CoreOp::SliceOf(_) => Option::Some(PrimKey::TokSliceOf),
        CoreOp::FnRef(_) => Option::Some(PrimKey::FnVal),
        CoreOp::Ext(k) => Option::Some(PrimKey::ExtOp(k)),
    }
}

/// Emits a structured operator-resolution diagnostic via `Diag`.
fn report_op_diag(code: &str, message: &str, help: Option<&str>, span: SourceSpan) with Diag + Alloc {
    let help_owned = match help {
        Option::Some(h) => Option::Some(String::from_str(h)),
        Option::None => Option::None,
    };
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(message),
        span: Option::Some(span),
        obligation: Option::None,
        help: help_owned,
    });
}

/// Appends decimal representation of `n` onto `out`.
fn push_u64_decimal(out: &mut String, n: u64) with Alloc {
    if n == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: Vec<u8> = Vec::new();
    let mut cur = n;
    while cur > 0u64
        decreases cur
    {
        let rem = cur % 10u64;
        digits.push(u8::truncate(rem) + b'0');
        cur = cur / 10u64;
    }
    let mut i = digits.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        match char::from_u32(digits[i] as u32) {
            Option::Some(c) => out.push(c),
            Option::None => {}
        }
    }
}

/// Formats a structured `Name` into `seg0::seg1::..` for `CoreNames.ext_op_paths` display.
fn format_name_path(name: &Name, out: &mut String) with Alloc {
    let comps = name.components();
    for i in 0usize..comps.len() {
        if i > 0usize {
            out.push_str("::");
        }
        match &comps[i] {
            NameComponent::Str(s) => out.push_str(s.as_str()),
            NameComponent::Num(n) => push_u64_decimal(out, *n),
        }
    }
}

/// Formats the canonical module-qualified display path of HIR item `item_id`.
fn format_item_display_path(hir: &HirArena, item_id: HirItemId) -> String with Alloc
    requires (item_id.index() as usize) < hir.items.len()
{
    let scope = hir.item_scope_names(item_id);
    let mut out = String::new();
    for i in 0usize..scope.len() {
        if i > 0usize {
            out.push_str("::");
        }
        format_name_path(&scope[i], &mut out);
    }
    out
}

/// Extracts the leaf string name of `name`, if its final component is a string segment.
fn name_leaf_matches(name: &Name, target: &str) -> bool {
    let comps = name.components();
    if comps.len() == 0usize {
        return false;
    }
    match &comps[comps.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == target,
        NameComponent::Num(_) => false,
    }
}

/// Reads 8 bytes at `offset..offset + 8` of `digest` as a little-endian `u64`.
fn digest_u64_le_at(digest: &Digest, offset: usize) -> u64
    requires offset + 8usize <= 32usize
{
    let b = digest.as_bytes();
    (b[offset] as u64)
        | ((b[offset + 1usize] as u64) << 8u32)
        | ((b[offset + 2usize] as u64) << 16u32)
        | ((b[offset + 3usize] as u64) << 24u32)
        | ((b[offset + 4usize] as u64) << 32u32)
        | ((b[offset + 5usize] as u64) << 40u32)
        | ((b[offset + 6usize] as u64) << 48u32)
        | ((b[offset + 7usize] as u64) << 56u32)
}

/// Executable resolver matching `resolve_surface_op_spec` 1-to-1 against `tcb::spec::tags::resolve_tag`.
pub fn resolve_surface_op(
    tag: &TcbSurfTag,
    ty: &OperandTy,
) -> (res: Option<ResolvedCoreOp>)
    ensures match &res {
        Option::Some(r) => resolve_tag(tag, ty).is_some()
            && resolve_surface_op_spec(*tag, *ty) == Option::Some(r.tagged)
            && r.needs_site == r.tagged.op.may_trap()
            && !r.swap_operands,
        Option::None => resolve_surface_op_spec(*tag, *ty).is_none(),
    }
{
    if resolve_tag(tag, ty).is_none() {
        return Option::None;
    }
    let sg: Sg = operand_ty_signedness(ty);
    let tagged_opt: Option<Tagged> = match tag {
        TcbSurfTag::Add => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Add, sg, w), SurfTag::OpArith(Bin::Add, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Sub => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Sub, sg, w), SurfTag::OpArith(Bin::Sub, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Mul => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Mul, sg, w), SurfTag::OpArith(Bin::Mul, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Div => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Div, sg, w), SurfTag::OpArith(Bin::Div, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Rem => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Rem, sg, w), SurfTag::OpArith(Bin::Rem, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Shl => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Shl, sg, w), SurfTag::OpArith(Bin::Shl, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Shr => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Shr, sg, w), SurfTag::OpArith(Bin::Shr, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Neg => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Chk(Bin::Sub, Sg::S, w), SurfTag::OpArith(Bin::Sub, Sg::S))),
            Option::None => Option::None,
        }
        TcbSurfTag::BitAnd => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::And, w, PrimKey::Bitwise(Bin::And, w)),
                SurfTag::OpBitwise(Bin::And),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::BitOr => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Or, w, PrimKey::Bitwise(Bin::Or, w)),
                SurfTag::OpBitwise(Bin::Or),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::BitXor => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Xor, w, PrimKey::Bitwise(Bin::Xor, w)),
                SurfTag::OpBitwise(Bin::Xor),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::Not => match ty {
            OperandTy::Bool => Option::Some(Tagged::new(CoreOp::BNot, SurfTag::OpBoolNot)),
            _ => match operand_ty_width(ty) {
                Option::Some(w) => Option::Some(Tagged::new(CoreOp::Not(w), SurfTag::OpBitNot)),
                Option::None => Option::None,
            },
        }
        TcbSurfTag::Eq => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Eq, sg, w), SurfTag::OpCmp(CmpRel::Eq, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Ne => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Ne, sg, w), SurfTag::OpCmp(CmpRel::Ne, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Lt => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Lt, sg, w), SurfTag::OpCmp(CmpRel::Lt, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Le => match scalar_operand_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(CoreOp::Cmp(CmpRel::Le, sg, w), SurfTag::OpCmp(CmpRel::Le, sg))),
            Option::None => Option::None,
        }
        TcbSurfTag::Index => Option::Some(Tagged::new(CoreOp::Index, SurfTag::SubscriptIdx)),
        TcbSurfTag::IndexUpdate => Option::Some(Tagged::new(CoreOp::Update, SurfTag::SubscriptUpd)),
        TcbSurfTag::SubSlice => Option::Some(Tagged::new(CoreOp::SubSlice, SurfTag::RangeSubSlice)),
        TcbSurfTag::As(dst) => match (scalar_operand_width(ty), scalar_operand_width(dst)) {
            (Option::Some(w_from), Option::Some(w_to)) => Option::Some(Tagged::new(
                CoreOp::Widen(sg, w_from, w_to),
                SurfTag::CastAs(sg, w_to),
            )),
            _ => Option::None,
        }
        TcbSurfTag::Narrow(dst) => match (scalar_operand_width(ty), scalar_operand_width(dst)) {
            (Option::Some(w_from), Option::Some(w_to)) => {
                let dst_sg: Sg = operand_ty_signedness(dst);
                Option::Some(Tagged::new(
                    CoreOp::Narrow(sg, w_from, dst_sg, w_to),
                    SurfTag::MethodNarrow(sg, dst_sg, w_to),
                ))
            }
            _ => Option::None,
        }
        TcbSurfTag::WrappingAdd => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Add, w, PrimKey::ArithWrap(Bin::Add, sg, w)),
                SurfTag::MethodWrap(Bin::Add, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingSub => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, sg, w)),
                SurfTag::MethodWrap(Bin::Sub, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingMul => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Mul, w, PrimKey::ArithWrap(Bin::Mul, sg, w)),
                SurfTag::MethodWrap(Bin::Mul, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingDiv => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Div, w, PrimKey::ArithWrap(Bin::Div, sg, w)),
                SurfTag::MethodWrap(Bin::Div, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingRem => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Rem, w, PrimKey::ArithWrap(Bin::Rem, sg, w)),
                SurfTag::MethodWrap(Bin::Rem, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingShl => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Shl, w, PrimKey::ArithWrap(Bin::Shl, sg, w)),
                SurfTag::MethodWrap(Bin::Shl, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingShr => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Shr, w, PrimKey::ArithWrap(Bin::Shr, sg, w)),
                SurfTag::MethodWrap(Bin::Shr, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::WrappingNeg => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Wrap(Bin::Sub, w, PrimKey::ArithWrap(Bin::Sub, sg, w)),
                SurfTag::MethodWrap(Bin::Sub, sg),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::Truncate(dst) => match (operand_ty_width(ty), operand_ty_width(dst)) {
            (Option::Some(w_from), Option::Some(w_to)) => Option::Some(Tagged::new(
                CoreOp::Trunc(w_from, w_to, PrimKey::Trunc(w_from, w_to)),
                SurfTag::MethodTrunc(w_to),
            )),
            _ => Option::None,
        }
        TcbSurfTag::CastSigned | TcbSurfTag::CastUnsigned => match operand_ty_width(ty) {
            Option::Some(w) => Option::Some(Tagged::new(
                CoreOp::Trunc(w, w, PrimKey::Trunc(w, w)),
                SurfTag::MethodTrunc(w),
            )),
            Option::None => Option::None,
        }
        TcbSurfTag::GetUnchecked => Option::Some(Tagged::new(
            CoreOp::IndexU(PrimKey::IdxUnchecked),
            SurfTag::MethodGetUnchecked,
        )),
        TcbSurfTag::UpdateUnchecked => Option::Some(Tagged::new(
            CoreOp::UpdateU(PrimKey::UpdUnchecked),
            SurfTag::MethodSetUnchecked,
        )),
        TcbSurfTag::SubSliceUnchecked => Option::Some(Tagged::new(
            CoreOp::SubSlice,
            SurfTag::RangeSubSlice,
        )),
    };
    match tagged_opt {
        Option::Some(tagged) => Option::Some(ResolvedCoreOp {
            tagged,
            prim_key: core_op_prim_key(tagged.op),
            needs_site: tagged.op.may_trap(),
            swap_operands: false,
        }),
        Option::None => Option::None,
    }
}

/// Executable constant-fold resolver for `/`, `%`, `<<`, `>>` against literal `rhs_lit`.
/// Returns `Option::None` unless `tcb::spec::tags::wf_const_fold_ok(tag, ty, rhs_lit)` succeeds.
pub fn resolve_folded_arith(
    tag: &TcbSurfTag,
    ty: &OperandTy,
    rhs_lit: u64,
) -> (res: Option<ResolvedCoreOp>)
    ensures match &res {
        Option::Some(r) => wf_const_fold_ok(tag, ty, rhs_lit)
            && resolve_folded_arith_spec(*tag, *ty, rhs_lit) == Option::Some(r.tagged)
            && !r.needs_site,
        Option::None => resolve_folded_arith_spec(*tag, *ty, rhs_lit).is_none(),
    }
{
    if !wf_const_fold_ok(tag, ty, rhs_lit) {
        return Option::None;
    }
    let w: W = match operand_ty_width(ty) {
        Option::Some(width) => width,
        Option::None => return Option::None,
    };
    let sg: Sg = operand_ty_signedness(ty);
    let tagged_opt: Option<Tagged> = match tag {
        TcbSurfTag::Div => Option::Some(Tagged::new(
            CoreOp::Wrap(Bin::Div, w, PrimKey::ArithFolded(Bin::Div, sg, w)),
            SurfTag::FoldedArith(Bin::Div, sg),
        )),
        TcbSurfTag::Rem => Option::Some(Tagged::new(
            CoreOp::Wrap(Bin::Rem, w, PrimKey::ArithFolded(Bin::Rem, sg, w)),
            SurfTag::FoldedArith(Bin::Rem, sg),
        )),
        TcbSurfTag::Shl => Option::Some(Tagged::new(
            CoreOp::Wrap(Bin::Shl, w, PrimKey::ArithFolded(Bin::Shl, sg, w)),
            SurfTag::FoldedArith(Bin::Shl, sg),
        )),
        TcbSurfTag::Shr => Option::Some(Tagged::new(
            CoreOp::Wrap(Bin::Shr, w, PrimKey::ArithFolded(Bin::Shr, sg, w)),
            SurfTag::FoldedArith(Bin::Shr, sg),
        )),
        _ => Option::None,
    };
    match tagged_opt {
        Option::Some(tagged) => Option::Some(ResolvedCoreOp {
            tagged,
            prim_key: core_op_prim_key(tagged.op),
            needs_site: false,
            swap_operands: false,
        }),
        Option::None => Option::None,
    }
}

/// Maps an executable HIR binary operator (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, `&`, `|`, `^`,
/// `==`, `!=`, `<`, `<=`, `>`, `>=`) and its primary operand type to a verified `ResolvedCoreOp`.
///
/// Surface `a > b` and `a >= b` canonicalize to `CmpRel::Lt` / `CmpRel::Le` with `swap_operands = true`.
pub fn resolve_hir_binop(
    op: HirBinOp,
    operand_ty: &OperandTy,
    explicit_tag: Option<TcbSurfTag>,
    span: SourceSpan,
) -> (res: Option<ResolvedCoreOp>) with Diag + Alloc
    ensures match &res {
        Option::Some(r) => r.needs_site == r.tagged.op.may_trap(),
        Option::None => true,
    }
{
    let swap: bool = match op {
        HirBinOp::Gt | HirBinOp::Ge => true,
        _ => false,
    };
    let resolved: Option<ResolvedCoreOp> = match explicit_tag {
        Option::Some(tag) => resolve_surface_op(&tag, operand_ty),
        Option::None => {
            let tag_opt: Option<TcbSurfTag> = match op {
                HirBinOp::Add => Option::Some(TcbSurfTag::Add),
                HirBinOp::Sub => Option::Some(TcbSurfTag::Sub),
                HirBinOp::Mul => Option::Some(TcbSurfTag::Mul),
                HirBinOp::Div => Option::Some(TcbSurfTag::Div),
                HirBinOp::Rem => Option::Some(TcbSurfTag::Rem),
                HirBinOp::Shl => Option::Some(TcbSurfTag::Shl),
                HirBinOp::Shr => Option::Some(TcbSurfTag::Shr),
                HirBinOp::BitAnd => Option::Some(TcbSurfTag::BitAnd),
                HirBinOp::BitOr => Option::Some(TcbSurfTag::BitOr),
                HirBinOp::BitXor => Option::Some(TcbSurfTag::BitXor),
                HirBinOp::Eq => Option::Some(TcbSurfTag::Eq),
                HirBinOp::Ne => Option::Some(TcbSurfTag::Ne),
                HirBinOp::Lt | HirBinOp::Gt => Option::Some(TcbSurfTag::Lt),
                HirBinOp::Le | HirBinOp::Ge => Option::Some(TcbSurfTag::Le),
                HirBinOp::And
                | HirBinOp::Or
                | HirBinOp::Implies
                | HirBinOp::Iff
                | HirBinOp::Append => Option::None,
            };
            match tag_opt {
                Option::Some(tag) => resolve_surface_op(&tag, operand_ty),
                Option::None => {
                    report_op_diag(
                        "t12-unsupported-binop",
                        "binary operator does not lower to a straight-line Core0 operation",
                        Option::Some("lower short-circuiting boolean or ghost operators via control flow or SpecOp"),
                        span,
                    );
                    return Option::None;
                }
            }
        }
    };
    match resolved {
        Option::Some(r) => Option::Some(ResolvedCoreOp {
            tagged: r.tagged,
            prim_key: r.prim_key,
            needs_site: r.tagged.op.may_trap(),
            swap_operands: swap,
        }),
        Option::None => {
            report_op_diag(
                "t12-invalid-binop-type",
                "binary operator is not defined for this operand type in the operator table",
                Option::None,
                span,
            );
            Option::None
        }
    }
}

/// Maps an executable HIR unary operator (`-`, `!`) and its operand type to a verified
/// `ResolvedCoreOp`.
pub fn resolve_hir_unop(
    op: HirUnOp,
    operand_ty: &OperandTy,
    explicit_tag: Option<TcbSurfTag>,
    span: SourceSpan,
) -> (res: Option<ResolvedCoreOp>) with Diag + Alloc
    ensures match &res {
        Option::Some(r) => r.needs_site == r.tagged.op.may_trap() && !r.swap_operands,
        Option::None => true,
    }
{
    let resolved: Option<ResolvedCoreOp> = match explicit_tag {
        Option::Some(tag) => resolve_surface_op(&tag, operand_ty),
        Option::None => match op {
            HirUnOp::Neg => resolve_surface_op(&TcbSurfTag::Neg, operand_ty),
            HirUnOp::Not => resolve_surface_op(&TcbSurfTag::Not, operand_ty),
            HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef => {
                report_op_diag(
                    "t12-non-scalar-unop",
                    "borrow or dereference unary operator must lower through place/deref elaboration",
                    Option::None,
                    span,
                );
                return Option::None;
            }
        },
    };
    match resolved {
        Option::Some(r) => Option::Some(ResolvedCoreOp {
            tagged: r.tagged,
            prim_key: r.prim_key,
            needs_site: r.tagged.op.may_trap(),
            swap_operands: false,
        }),
        Option::None => {
            report_op_diag(
                "t12-invalid-unop-type",
                "unary operator is not defined for this operand type in the operator table",
                Option::Some("unary `-` requires a signed machine integer; use `wrapping_neg` on unsigned types"),
                span,
            );
            Option::None
        }
    }
}

/// Resolves an explicit `as` cast (`src as dst`), verifying `is_lossless_as_pair` via the operator table.
pub fn resolve_hir_as_cast(
    src: &OperandTy,
    dst: &OperandTy,
    span: SourceSpan,
) -> (res: Option<ResolvedCoreOp>) with Diag + Alloc
    ensures match &res {
        Option::Some(r) => is_lossless_as_pair(src, dst) && !r.needs_site,
        Option::None => true,
    }
{
    if !is_lossless_as_pair(src, dst) {
        report_op_diag(
            "t12-lossy-as-cast",
            "`as` only permits lossless widening casts between machine scalar types",
            Option::Some("use `T::narrow(x)` for checked narrowing or `T::truncate(x)` for explicit truncation"),
            span,
        );
        return Option::None;
    }
    let tag = TcbSurfTag::As(copy_operand_ty(dst));
    match resolve_surface_op(&tag, src) {
        Option::Some(r) => {
            if r.needs_site {
                report_op_diag(
                    "t12-unexpected-trapping-as",
                    "internal error: lossless `as` cast resolved to a trapping Core0 op",
                    Option::None,
                    span,
                );
                Option::None
            } else {
                Option::Some(r)
            }
        }
        Option::None => {
            report_op_diag(
                "t12-invalid-as-cast",
                "unable to resolve lossless `as` cast in the operator table",
                Option::None,
                span,
            );
            Option::None
        }
    }
}

/// Resolves a target-first checked narrowing `dst::narrow(src)` to `CoreOp::Narrow` with
/// `SurfTag::MethodNarrow` and `needs_site == true`.
pub fn resolve_hir_narrow(
    src: &OperandTy,
    dst: &OperandTy,
    span: SourceSpan,
) -> (res: Option<ResolvedCoreOp>) with Diag + Alloc
    ensures match &res {
        Option::Some(r) => r.needs_site,
        Option::None => true,
    }
{
    let tag = TcbSurfTag::Narrow(copy_operand_ty(dst));
    match resolve_surface_op(&tag, src) {
        Option::Some(r) => {
            if !r.needs_site {
                report_op_diag(
                    "t12-unexpected-nontrapping-narrow",
                    "internal error: checked `T::narrow` resolved to a non-trapping Core0 op",
                    Option::None,
                    span,
                );
                Option::None
            } else {
                Option::Some(r)
            }
        }
        Option::None => {
            report_op_diag(
                "t12-invalid-narrow",
                "checked `T::narrow` is not defined for this source/target operand pair",
                Option::Some("`char::narrow` accepts `u32`; integer `T::narrow` accepts scalar integers and `char`"),
                span,
            );
            Option::None
        }
    }
}

/// Builds a canonical `Tagged` payload for structural Core₀ operations (aggregates, slices,
/// raw memory, tokens, `select`, `fn_ref`) whose surface tags are 1-to-1 with their `CoreOp`.
pub open(pub) fn tag_structural_op(op: CoreOp) -> (t: Tagged)
    ensures t.op == op
{
    let tag: SurfTag = match op {
        CoreOp::Select => SurfTag::CondSelect,
        CoreOp::Make(_, _) => SurfTag::AggMake,
        CoreOp::Get(_) => SurfTag::AggGet,
        CoreOp::Take(_) => SurfTag::AggTake,
        CoreOp::Tag => SurfTag::AggTag,
        CoreOp::SetField(_) => SurfTag::AggSetField,
        CoreOp::ArrSplat(_) => SurfTag::ArrSplat,
        CoreOp::Index => SurfTag::SubscriptIdx,
        CoreOp::Update => SurfTag::SubscriptUpd,
        CoreOp::IndexU(_) => SurfTag::MethodGetUnchecked,
        CoreOp::UpdateU(_) => SurfTag::MethodSetUnchecked,
        CoreOp::Len => SurfTag::MethodLen,
        CoreOp::SubSlice => SurfTag::RangeSubSlice,
        CoreOp::Load(_) => SurfTag::PtrLoad,
        CoreOp::Store(_) => SurfTag::PtrStore,
        CoreOp::PtrAdd(_) => SurfTag::PtrOffset,
        CoreOp::TokOp(tp) => SurfTag::TokManip(tp),
        CoreOp::SliceOf(_) => SurfTag::TokSliceOf,
        CoreOp::FnRef(_) => SurfTag::FnVal,
        CoreOp::Ext(k) => SurfTag::ExtCall(k),
        CoreOp::Not(_) => SurfTag::OpBitNot,
        CoreOp::BNot => SurfTag::OpBoolNot,
        CoreOp::Chk(b, s, _) => SurfTag::OpArith(b, s),
        CoreOp::Wrap(Bin::And, _, _) => SurfTag::OpBitwise(Bin::And),
        CoreOp::Wrap(Bin::Or, _, _) => SurfTag::OpBitwise(Bin::Or),
        CoreOp::Wrap(Bin::Xor, _, _) => SurfTag::OpBitwise(Bin::Xor),
        CoreOp::Wrap(b, _, _) => SurfTag::MethodWrap(b, Sg::U),
        CoreOp::Cmp(r, s, _) => SurfTag::OpCmp(r, s),
        CoreOp::Widen(s, _, w_to) => SurfTag::CastAs(s, w_to),
        CoreOp::Trunc(_, w_to, _) => SurfTag::MethodTrunc(w_to),
        CoreOp::Narrow(s_from, _, s_to, w_to) => SurfTag::MethodNarrow(s_from, s_to, w_to),
    };
    Tagged::new(op, tag)
}

/// Checks whether HIR item `callee` carries `#[ext_op(def)]` and resolves its content-addressed
/// `OpKey` (`hash(def)`), `ExtRef`, and display path.
pub fn resolve_ext_op_binding(
    hir: &HirArena,
    callee: HirItemId,
) -> (binding: Option<ExtOpBinding>) with Diag + Alloc
    requires (callee.index() as usize) < hir.items.len()
    ensures match &binding {
        Option::Some(b) => b.decl_item == callee,
        Option::None => true,
    }
{
    let item = hir.item(callee);
    let mut ext_def_key: Option<String> = Option::None;
    let mut found_attr = false;
    for i in 0usize..item.attrs.len() {
        let aid = item.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            let attr = hir.attr(aid);
            match &attr.kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::ExtOp, key, adds: _ } => {
                    found_attr = true;
                    match key {
                        Option::Some(k) => {
                            ext_def_key = Option::Some(k.clone());
                        }
                        Option::None => {}
                    }
                    break;
                }
                _ => {}
            }
        }
    }
    if !found_attr {
        return Option::None;
    }
    let def_key: String = match ext_def_key {
        Option::Some(k) => {
            if k.is_empty() {
                report_op_diag(
                    "ext-op-empty-def",
                    "`#[ext_op(def)]` requires a non-empty backing `ghost fn` path",
                    Option::None,
                    item.span.copy(),
                );
                return Option::None;
            }
            k
        }
        Option::None => {
            report_op_diag(
                "ext-op-missing-def",
                "`#[ext_op(def)]` requires a backing `open(pub) ghost fn` argument",
                Option::None,
                item.span.copy(),
            );
            return Option::None;
        }
    };
    let is_bodiless_fn: bool = match &item.kind {
        HirItemKind::Fn { body: Option::None, .. } => true,
        _ => false,
    };
    if !is_bodiless_fn {
        report_op_diag(
            "ext-op-must-be-bodiless-fn",
            "`#[ext_op(def)]` is only valid on a bodiless `fn` declaration",
            Option::None,
            item.span.copy(),
        );
        return Option::None;
    }
    let mut exact_match: Option<HirItemId> = Option::None;
    let mut same_mod_match: Option<HirItemId> = Option::None;
    let mut leaf_match: Option<HirItemId> = Option::None;
    for i in 0usize..hir.items.len() {
        let cand = &hir.items[i];
        let is_ghost_fn: bool = match &cand.kind {
            HirItemKind::Fn { mode: HirMode::Ghost, .. } => true,
            _ => false,
        };
        if !is_ghost_fn {
            continue;
        }
        let cand_path = format_item_display_path(hir, cand.id);
        if cand_path.as_str() == def_key.as_str() {
            exact_match = Option::Some(cand.id);
            break;
        }
        if name_leaf_matches(&cand.name, def_key.as_str()) {
            if cand.parent_mod == item.parent_mod && same_mod_match.is_none() {
                same_mod_match = Option::Some(cand.id);
            }
            if leaf_match.is_none() {
                leaf_match = Option::Some(cand.id);
            }
        }
    }
    let def_item: HirItemId = match exact_match {
        Option::Some(id) => id,
        Option::None => match same_mod_match {
            Option::Some(id) => id,
            Option::None => match leaf_match {
                Option::Some(id) => id,
                Option::None => {
                    report_op_diag(
                        "ext-op-unresolved-def",
                        "could not resolve backing `ghost fn` referenced by `#[ext_op(def)]`",
                        Option::Some("ensure the target is a `pub open(pub) ghost fn` in scope"),
                        item.span.copy(),
                    );
                    return Option::None;
                }
            },
        },
    };
    let def_path = if (def_item.index() as usize) < hir.items.len() {
        format_item_display_path(hir, def_item)
    } else {
        def_key
    };
    let mut hasher = Blake3Hasher::new();
    hasher.update(b"tactile.ext_op\0");
    hasher.update(hir.crate_source_hash.as_bytes().as_slice());
    hasher.update(def_path.as_bytes());
    hasher.update_u32_le(def_item.index());
    let def_digest = hasher.finalize();
    let op_key = op_key_from_def_digest(&def_digest);
    let ext_ref = ExtRef::from_raw(digest_u64_le_at(&def_digest, 8usize));
    Option::Some(ExtOpBinding {
        decl_item: callee,
        def_item,
        op_key,
        ext_ref,
        def_path,
    })
}

/// Emits the `Tagged` Core₀ operation for a resolved `#[ext_op(def)]` call (`CoreOp::Ext(k)`
/// paired with `SurfTag::ExtCall(k)`).
pub open(pub) fn emit_ext_op_tagged(key: OpKey) -> (t: Tagged)
    ensures t == resolve_ext_op_spec(key) && !t.op.may_trap()
{
    Tagged::new(CoreOp::Ext(key), SurfTag::ExtCall(key))
}

/// Derives a deterministic 64-bit `OpKey` from the BLAKE3 content digest of an `#[ext_op(def)]`
/// backing ghost definition.
pub fn op_key_from_def_digest(def_digest: &Digest) -> (key: OpKey)
    ensures true
{
    OpKey::from_raw(digest_u64_le_at(def_digest, 0usize))
}

// ---- Soundness Laws -----------------------------------------------------------------------------

/// Implicit surface operators (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, unary `-`, `[]`, `[] =`,
/// `&[a..b]`, `as`, `&`, `|`, `^`, `!`, `==`, `!=`, `<`, `<=`) NEVER elaborate to wrapping
/// arithmetic, bit truncation, or unchecked indexing.
pub law implicit_surface_never_emits_wrap_or_unchecked(
    tag: TcbSurfTag,
    ty: OperandTy,
    t: Tagged,
)
    requires is_implicit_surface_tag(&tag)
    requires resolve_surface_op_spec(tag, ty) == Option::Some(t)
    ensures !core_op_is_wrapping_or_unchecked(t.op)
    by crush([
        is_implicit_surface_tag,
        resolve_surface_op_spec,
        core_op_is_wrapping_or_unchecked,
        resolve_tag,
    ]);

/// Lossless `as` casts elaborate only when `tcb::spec::tags::is_lossless_as_pair` holds and
/// always emit `CoreOp::Widen`.
pub law as_cast_emits_widen_only_on_lossless_pairs(
    src: OperandTy,
    dst: OperandTy,
    t: Tagged,
)
    requires resolve_surface_op_spec(TcbSurfTag::As(dst), src) == Option::Some(t)
    ensures is_lossless_as_pair(&src, &dst) && !t.op.may_trap()
    by crush([
        resolve_surface_op_spec,
        resolve_tag,
        is_lossless_as_pair,
        CoreOp::may_trap,
    ]);

/// Any wrapping arithmetic, truncation, or unchecked indexing operation produced by
/// `resolve_surface_op_spec` originates from an explicit wrapping/truncating/unchecked surface tag.
pub law wrapping_and_unchecked_ops_require_explicit_tag(
    tag: TcbSurfTag,
    ty: OperandTy,
    t: Tagged,
)
    requires resolve_surface_op_spec(tag, ty) == Option::Some(t)
    requires core_op_is_wrapping_or_unchecked(t.op)
    ensures is_explicit_wrapping_or_unchecked_tag(&tag)
    by crush([
        resolve_surface_op_spec,
        core_op_is_wrapping_or_unchecked,
        is_explicit_wrapping_or_unchecked_tag,
    ]);

/// Every constant-folded division, remainder, or shift produced by `resolve_folded_arith_spec`
/// satisfies `tcb::spec::tags::wf_const_fold_ok` and never traps.
pub law folded_arith_preserves_const_fold_guard(
    tag: TcbSurfTag,
    ty: OperandTy,
    rhs_lit: u64,
    t: Tagged,
)
    requires resolve_folded_arith_spec(tag, ty, rhs_lit) == Option::Some(t)
    ensures wf_const_fold_ok(&tag, &ty, rhs_lit) && !t.op.may_trap()
    by crush([resolve_folded_arith_spec, CoreOp::may_trap]);

/// Every `#[ext_op(def)]` call produces `CoreOp::Ext(k)` paired with `SurfTag::ExtCall(k)` and
/// never traps.
#[simp]
pub law ext_op_carries_matching_op_key(key: OpKey)
    ensures resolve_ext_op_spec(key) == Tagged::new(CoreOp::Ext(key), SurfTag::ExtCall(key))
        && !resolve_ext_op_spec(key).op.may_trap()
    by crush([resolve_ext_op_spec, CoreOp::may_trap]);
