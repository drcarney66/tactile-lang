//! Primitive keys and surface syntax tags recorded on Core operations (`pcb/corelang/tags.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.PrimKey`, `Pcb.SurfTag`).
//! Every Core instruction records the surface syntactic form it elaborated from (`SurfTag`), and
//! `wf` derives the permitted `PrimKey` from `(SurfTag, operand TyShape)` so `a + b` can never
//! silently elaborate to wrapping arithmetic.

use crate::corelang::ext::OpKey;
use crate::corelang::tok::TokPrim;
use crate::corelang::val::{Bin, CmpRel, Sg, W};

/// Closed primitive key family checked against `SurfTag` by `pcb::blk::wf` (`Pcb.PrimKey`).
#[kernel("Pcb.PrimKey")]
pub ghost enum PrimKey {
    /// Checked binary arithmetic or shift (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`).
    ArithChk(Bin, Sg, W),
    /// Explicit wrapping binary arithmetic or shift (`wrapping_add`, `wrapping_sub`, `wrapping_mul`, `wrapping_shl`, `wrapping_shr`).
    ArithWrap(Bin, Sg, W),
    /// Constant-folded `/`, `%`, `<<`, or `>>` re-verified against literal operands by `wf`.
    ArithFolded(Bin, Sg, W),
    /// Total bitwise binary operation (`&`, `|`, `^`).
    Bitwise(Bin, W),
    /// Total machine-word comparison (`==`, `!=`, `<`, `<=`).
    Cmp(CmpRel, Sg, W),
    /// Lossless `as` widening conversion (`w_from <= w_to`).
    Widen(Sg, W, W),
    /// Explicit bit truncation `T::truncate(x)` (`w_to <= w_from`).
    Trunc(W, W),
    /// Explicit checked narrowing `T::narrow(x)` (traps with `TrapKind::Narrow` when out of range).
    Narrow(Sg, W, Sg, W),
    /// Bitwise complement `!x` on machine words.
    BitNot(W),
    /// Logical negation `!b` on `bool`.
    BoolNot,
    /// Total branchless `select(cond, a, b)`.
    Select,
    /// Aggregate construction `CoreOp::Make`.
    AggMake,
    /// Non-linear aggregate field projection `CoreOp::Get`.
    AggGet,
    /// Linear aggregate field extraction `CoreOp::Take`.
    AggTake,
    /// Enum discriminant tag read `CoreOp::Tag`.
    AggTag,
    /// Consuming aggregate field update `CoreOp::SetField`.
    AggSetField,
    /// Small fixed-array splat `CoreOp::ArrSplat(n)` (`n <= 16`).
    ArrSplat,
    /// Checked array/slice indexing `a[i]`.
    IdxChk,
    /// Checked consuming array update `a[i] = v`.
    UpdChk,
    /// Explicit unchecked indexing `get_unchecked`.
    IdxUnchecked,
    /// Explicit unchecked consuming update `set_unchecked`.
    UpdUnchecked,
    /// Array/slice length `a.len()`.
    SliceLen,
    /// Checked sub-slice `a[lo..hi]`.
    SubSlice,
    /// Token-authorized pointer load `CoreOp::Load`.
    PtrLoad,
    /// Token-authorized pointer store `CoreOp::Store`.
    PtrStore,
    /// Wrapping pointer byte/element offset `CoreOp::PtrAdd`.
    PtrAdd,
    /// Linear token manipulation `CoreOp::TokOp`.
    TokManip(TokPrim),
    /// Frozen shared slice projection `CoreOp::SliceOf`.
    TokSliceOf,
    /// First-class function constant `CoreOp::FnRef`.
    FnVal,
    /// Userland `#[ext_op(def)]` extension operation `CoreOp::Ext(key)`.
    ExtOp(OpKey),
}

impl PrimKey {
    /// Whether `self` carries signed `Sg::S` arithmetic semantics (`Pcb.PrimKey.isSigned`).
    #[kernel("Pcb.PrimKey.isSigned")]
    pub fn is_signed(self) -> bool;

    /// Structural boolean equality on `PrimKey` (`Pcb.PrimKey.beq`).
    #[kernel("Pcb.PrimKey.beq")]
    pub fn beq(self, other: PrimKey) -> (eq: bool)
        ensures eq <==> (self == other);
}

/// Parser-recorded surface syntax tag attached to every Core operation (`Pcb.SurfTag`).
#[kernel("Pcb.SurfTag")]
pub ghost enum SurfTag {
    /// Surface binary arithmetic/shift operator (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`).
    OpArith(Bin, Sg),
    /// Constant-folded `/`, `%`, `<<`, or `>>` (`wf` checks literal RHS bounds).
    FoldedArith(Bin, Sg),
    /// Explicit `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `wrapping_shl`, or `wrapping_shr` method.
    MethodWrap(Bin, Sg),
    /// Surface bitwise operator (`&`, `|`, `^`).
    OpBitwise(Bin),
    /// Surface comparison operator (`==`, `!=`, `<`, `<=`).
    OpCmp(CmpRel, Sg),
    /// Lossless `as` widening cast.
    CastAs(Sg, W),
    /// Explicit `T::truncate(x)` method.
    MethodTrunc(W),
    /// Explicit checked `T::narrow(x)` method.
    MethodNarrow(Sg, Sg, W),
    /// Surface `!x` on machine words.
    OpBitNot,
    /// Surface `!b` on `bool`.
    OpBoolNot,
    /// Branchless `lang::prim::select`.
    CondSelect,
    /// Struct / enum / tuple / closure aggregate literal construction.
    AggMake,
    /// Non-linear field projection `s.f`.
    AggGet,
    /// Linear field extraction (`Take`).
    AggTake,
    /// Enum variant tag inspection.
    AggTag,
    /// Consuming field assignment `s.f = v`.
    AggSetField,
    /// Small `[v; N]` literal (`N <= 16`).
    ArrSplat,
    /// Checked subscript read `a[i]`.
    SubscriptIdx,
    /// Checked subscript write `a[i] = v`.
    SubscriptUpd,
    /// Explicit `get_unchecked`.
    MethodGetUnchecked,
    /// Explicit `set_unchecked`.
    MethodSetUnchecked,
    /// Array or slice `.len()`.
    MethodLen,
    /// Checked range sub-slice `a[lo..hi]`.
    RangeSubSlice,
    /// Token-authorized raw pointer read.
    PtrLoad,
    /// Token-authorized raw pointer write.
    PtrStore,
    /// Raw pointer `.add(..)` offset.
    PtrOffset,
    /// Linear token split/join/take/put/freeze/thaw operation.
    TokManip(TokPrim),
    /// Frozen slice projection from a token region.
    TokSliceOf,
    /// Function item reference.
    FnVal,
    /// Call to a userland `#[ext_op(def)]` item.
    ExtCall(OpKey),
}

impl SurfTag {
    /// Whether `self` came from an implicit checked surface operator (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, `a[i]`, `a[i] = v`, `a[lo..hi]`).
    pub open(pub) fn is_implicit_checked(self) -> bool {
        match self {
            SurfTag::OpArith(_, _)
            | SurfTag::SubscriptIdx
            | SurfTag::SubscriptUpd
            | SurfTag::RangeSubSlice => true,
            _ => false,
        }
    }

    /// Whether `self` came from an explicit wrapping, truncating, or unchecked method call.
    pub open(pub) fn is_explicit_unchecked_or_wrap(self) -> bool {
        match self {
            SurfTag::MethodWrap(_, _)
            | SurfTag::MethodTrunc(_)
            | SurfTag::MethodGetUnchecked
            | SurfTag::MethodSetUnchecked => true,
            _ => false,
        }
    }
}
