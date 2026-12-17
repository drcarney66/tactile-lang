//! Core dialect operations and surface-tagged instruction payloads (`pcb/corelang/ops.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.CoreOp`, `Pcb.Tagged`)
//! and `pcb/lean/Sim.lean` (`Pcb.coreOpBeq`).
//! Covers fixed-width signless word arithmetic, aggregates, fixed arrays and frozen slices,
//! token-mediated raw memory, function references, and userland `#[ext_op]` extensions.

use crate::corelang::ext::OpKey;
use crate::corelang::tags::{PrimKey, SurfTag};
use crate::corelang::tok::TokPrim;
use crate::corelang::types::TyIx;
use crate::corelang::val::{Bin, CmpRel, Sg, W};
use crate::dialect::FunId;
use lang::ghost_num::Nat;

/// Straight-line operations of the Core dialect (`Pcb.CoreOp`).
#[kernel("Pcb.CoreOp")]
pub ghost enum CoreOp {
    /// Total wrapping word arithmetic/shift or bitwise operation carrying its `PrimKey`.
    Wrap(Bin, W, PrimKey),
    /// Checked binary word arithmetic or shift (traps with `Overflow` or `DivZero`; requires a `Fun.sites` entry).
    Chk(Bin, Sg, W),
    /// Total word comparison yielding `Val::Bool`.
    Cmp(CmpRel, Sg, W),
    /// Lossless zero (`Sg::U`) or sign (`Sg::S`) extension from `w_from` to `w_to` (`w_from <= w_to`).
    Widen(Sg, W, W),
    /// Explicit low-bit truncation from `w_from` to `w_to` (`w_to <= w_from`) carrying its `PrimKey`.
    Trunc(W, W, PrimKey),
    /// Checked narrowing from `(sg_from, w_from)` to `(sg_to, w_to)` (traps with `Narrow` if out of range).
    Narrow(Sg, W, Sg, W),
    /// Bitwise complement `!x` on width `W`.
    Not(W),
    /// Boolean negation `!b`.
    BNot,
    /// Total branchless conditional selection `select(cond, v_true, v_false)`.
    Select,
    /// Aggregate construction `(agg_ty, variant_tag)` packing field operands into `Val::Agg`.
    Make(TyIx, Nat),
    /// Non-linear aggregate field projection `agg.idx` (`wf` forbids `Get` on linear aggregates).
    Get(Nat),
    /// Linear aggregate field extraction returning `(field_val, residual_agg_with_unit)`.
    Take(Nat),
    /// Reads the variant discriminant tag of `Val::Agg(tag, _)` as `Val::Word(W::W64, tag % 2^64)`.
    Tag,
    /// Consuming aggregate field replacement returning the updated `Val::Agg` (`wf` marks source slot dead).
    SetField(Nat),
    /// Small fixed-array splat `[v; n]` (`wf` caps `n <= 16`; larger arrays use `lang::array::splat` loop).
    ArrSplat(Nat),
    /// Checked array/slice indexing `a[i]` (traps with `Bounds` when `i >= a.size()`).
    Index,
    /// Checked consuming array update `a[i] = v` (traps with `Bounds` when `i >= a.size()`).
    Update,
    /// Explicit unchecked indexing `get_unchecked` (`Stuck` if out of bounds) carrying its `PrimKey`.
    IndexU(PrimKey),
    /// Explicit unchecked consuming array update `set_unchecked` (`Stuck` if out of bounds) carrying its `PrimKey`.
    UpdateU(PrimKey),
    /// Array or slice length returning `Val::Word(W::W64, elems.size() % 2^64)`.
    Len,
    /// Checked sub-slice `a[lo..hi]` (traps with `Bounds` unless `lo <= hi && hi <= elems.size()`).
    SubSlice,
    /// Token-authorized raw memory load `(ptr, tok) -> (val, tok)` at non-linear value type `TyIx`.
    Load(TyIx),
    /// Token-authorized raw memory store `(ptr, val, tok) -> tok_next` at value type `TyIx`.
    Store(TyIx),
    /// Wrapping 64-bit pointer offset `(ptr, off) -> Val::Ptr((ptr + off) % 2^64)`.
    PtrAdd(TyIx),
    /// Linear permission token manipulation (`Split`, `Join`, `Take`, `PutElem`, `Freeze`, `Thaw`).
    TokOp(TokPrim),
    /// Reads all initialized token-free cells of `Tok::Cells` as a frozen slice `(slice_val, tok)`.
    SliceOf(TyIx),
    /// Materializes a first-class function value `Val::Fn(fid)`.
    FnRef(FunId),
    /// Invokes a total userland `#[ext_op(def)]` ghost operation over token-free `Val`s.
    Ext(OpKey),
}

impl CoreOp {
    /// Structural boolean equality on `CoreOp` (`Pcb.coreOpBeq` in `Sim.lean`).
    #[kernel("Pcb.coreOpBeq")]
    pub fn beq(self, other: CoreOp) -> (eq: bool)
        ensures eq <==> (self == other);

    /// Whether `self` may synchronously trap (`Chk`, `Narrow`, `Index`, `Update`, `SubSlice`).
    pub open(pub) fn may_trap(self) -> bool {
        match self {
            CoreOp::Chk(_, _, _)
            | CoreOp::Narrow(_, _, _, _)
            | CoreOp::Index
            | CoreOp::Update
            | CoreOp::SubSlice => true,
            _ => false,
        }
    }

    /// Whether `self` consumes its first operand slot even when non-linear (`SetField`, `Update`, `UpdateU`).
    pub open(pub) fn consumes_target_slot(self) -> bool {
        match self {
            CoreOp::SetField(_) | CoreOp::Update | CoreOp::UpdateU(_) => true,
            _ => false,
        }
    }
}

/// Core operation paired with the surface syntax tag it elaborated from (`Pcb.Tagged`).
#[kernel("Pcb.Tagged")]
pub ghost struct Tagged {
    /// Underlying Core operation executed by `CoreD::op`.
    pub op: CoreOp,
    /// Parser-recorded surface form checked against `op` and operand types by `wf`.
    pub tag: SurfTag,
}

impl Tagged {
    /// Constructs a `Tagged` Core operation from `(op, tag)`.
    pub open(pub) fn new(op: CoreOp, tag: SurfTag) -> (t: Tagged)
        ensures t.op == op && t.tag == tag
    {
        Tagged { op, tag }
    }
}
