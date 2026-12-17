//! MIR dialect `MirD<Wo, X>`, 64-bit values, flat memory state, LIR-style register-type side table,
//! and executable `ir::Dialect` mirrors (`machine/mir/dialect.tl`).
//!
//! Ghost definitions bind 1-to-1 to `machine/lean/CoreMir.lean` (`Machine.MirRegTy`, `Machine.MirVal`,
//! `Machine.embedCoreVal`, `Machine.projectMirVal`, `Machine.mirValMatchesCore`, `Machine.MirRegion`,
//! `Machine.MirSt`, `Machine.MirFunSpec`, `Machine.MirOp`, `Machine.mirOpToCoreOp`,
//! `Machine.mirOpToSymOp`, `Machine.mirStepOp`, `Machine.MirD`, `Machine.mirDialectBoundary`,
//! `Machine.mirComposes`).
//!
//! Executable mirrors (`MirRegTyX`, `MirValX`, `MirOpX`, `MirFunSpecX`) implement `ir::dialect::Dialect`
//! for `MirD<Wo, X>` and concrete `MirDX` via `#[derive(Quote)]` + `#[quote_of(..)]`, keeping pointers
//! apart from integers in the register-type side table.

use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{
    Bin as BinX, BitSet, CmpRel as CmpRelX, DefaultOracle, Dialect as ExecDialect, FunId as FunIdX,
    OpKey as OpKeyX, PrimKey as PrimKeyX, Pt, Radix as RadixX, Sg as SgX, Tok as TokX,
    TokPrim as TokPrimX, Val as ValX, W as WX, tree_entries_sorted,
};
use ir::fun::{Block, Clause as ClauseX, FunArena, Inst, Opnd, Term};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use pcb::blk::syntax::{ExternId, Fun};
use pcb::check::{
    Composes, DialectBoundary, MachIface, composes_of_realizable_det,
};
use pcb::corelang::ext::{EmptyExts, Exts, OpKey};
use pcb::corelang::ops::CoreOp;
use pcb::corelang::tags::PrimKey;
use pcb::corelang::tok::{Tok, TokPrim};
use pcb::corelang::trace::{CoreTrace, Oracle, TraceEvent};
use pcb::corelang::val::{Bin, CmpRel, Sg, Val, ValRadix, Vals, W};
use pcb::dialect::{Dialect as GhostDialect, DialectReq, FunId, Step};
use pcb::radix::Radix;
use pcb::refine::list_rel2;
use pcb::sim::rule::SymOp;
use pcb::spec::{Clause, eval_pre_clauses};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use std::iter::seq_map;
use tactics_api::attrs::simp;

// ============================================================================
// 1. Ghost MIR Register Types, Values, Regions, State & Spec (`CoreMir.lean`)
// ============================================================================

/// LIR-style MIR virtual-register type side table entry (`Machine.MirRegTy`):
/// keeps pointers apart from integers and records canonical word widths inside 64-bit registers.
#[kernel("Machine.MirRegTy")]
pub ghost enum MirRegTy {
    /// Zero-sized unit slot.
    UnitTy,
    /// Boolean scalar slot (`0` or `1` in a 64-bit register).
    BoolTy,
    /// Signless machine word of logical width `W` held in a 64-bit register.
    Word(W),
    /// 64-bit memory pointer (distinct from integer `Word(W::W64)`).
    Ptr,
    /// 64-bit code symbol pointer.
    FnPtr,
    /// Fat `(ptr, len)` shared slice value backed by a frozen token region.
    Slice,
    /// Frame/aggregate slot occupying `Nat` bytes.
    AggSlot(Nat),
    /// Fixed-array frame slot occupying `Nat` bytes.
    ArrSlot(Nat),
    /// Erased linear ghost permission token.
    Erased,
}

impl MirRegTy {
    /// Structural boolean equality on `MirRegTy` (`Machine.MirRegTy.beq`).
    #[kernel("Machine.MirRegTy.beq")]
    pub fn beq(self, other: MirRegTy) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Machine.MirRegTy.eq_of_beq`).
    #[kernel("Machine.MirRegTy.eq_of_beq")]
    pub law eq_of_beq(a: MirRegTy, b: MirRegTy)
        requires a.beq(b) == true
        ensures a == b;
}

/// 64-bit canonical MIR values (`Machine.MirVal`, `numNested == 0`).
///
/// Scalar integers live in 64-bit words tagged by logical width `W`; pointers carry 64-bit
/// addresses; frozen slices carry `(ptr, len)` fat pairs backed by token regions; linear
/// tokens erase to `TokRef`.
#[kernel("Machine.MirVal")]
pub ghost enum MirVal {
    /// Zero-sized unit value.
    Unit,
    /// Boolean value `bool`.
    Bool(bool),
    /// 64-bit register holding a canonical `W`-bit unsigned value.
    Word64(W, Nat),
    /// 64-bit virtual address.
    Ptr(Nat),
    /// Code symbol pointer referencing internal function `FunId`.
    Fn(FunId),
    /// Aggregate slot value `(discr, fields)`.
    Agg(Nat, ValRadix),
    /// Array / slice slot value.
    Arr(ValRadix),
    /// Zero-copy `(ptr, len)` fat slice view into a frozen token region.
    Slice(Nat, Nat, ValRadix),
    /// Erased runtime token carrying ghost region provenance.
    TokRef(Tok),
}

/// Exact embedding of Core `Val` into `MirVal` (`Machine.embedCoreVal`).
#[kernel("Machine.embedCoreVal")]
pub ghost fn embed_core_val(v: Val) -> MirVal;

/// Exact projection from `MirVal` back to Core `Val` (`Machine.projectMirVal`).
#[kernel("Machine.projectMirVal")]
pub open(pub) ghost fn project_mir_val(v: MirVal) -> Val;

/// Canonical value correspondence between Core `Val` and `MirVal` (`Machine.mirValMatchesCore`).
#[kernel("Machine.mirValMatchesCore")]
pub ghost fn mir_val_matches_core(v_a: Val, v_b: MirVal) -> Prop;

/// Region descriptor in MIR memory: `(base, len, elem_bytes)` for a linear token or frame slot
/// (`Machine.MirRegion`).
#[kernel("Machine.MirRegion")]
pub ghost struct MirRegion {
    /// Base virtual address of the region.
    pub base: Nat,
    /// Length in bytes / addressable units.
    pub len: Nat,
    /// Element byte stride (defaults to `8` for word-addressed cells).
    pub elem_bytes: Nat,
}

impl MirRegion {
    /// Half-open address membership `addr in [self.base, self.base + self.len)` (`Machine.MirRegion.contains`).
    #[kernel("Machine.MirRegion.contains")]
    pub fn contains(self, addr: Nat) -> bool;

    /// Two regions overlap iff their half-open address intervals intersect (`Machine.MirRegion.overlaps`).
    #[kernel("Machine.MirRegion.overlaps")]
    pub fn overlaps(self, other: MirRegion) -> bool;

    /// Non-overlapping regions contain disjoint address sets (`Machine.MirRegion.disjoint_of_overlaps_false`).
    #[kernel("Machine.MirRegion.disjoint_of_overlaps_false")]
    pub law disjoint_of_overlaps_false(r1: MirRegion, r2: MirRegion, addr: Nat)
        requires r1.overlaps(r2) == false && r1.contains(addr) == true
        ensures r2.contains(addr) == false;
}

/// Flat MIR cell memory backed by a total address-to-value map plus O(log_16 N) `Radix` region
/// descriptors, tracked logical region values, packed `Nat` frozen-token bitset, and `CoreTrace`
/// (`Machine.MirSt`).
#[kernel("Machine.MirSt")]
pub ghost struct MirSt {
    /// Flat memory cells indexed by address.
    pub mem: ghost fn(Nat) -> Option<Val>,
    /// Token/frame-slot region descriptors indexed by packed region bit.
    pub regions: Radix<MirRegion>,
    /// Tracked logical Core value per packed region bit.
    pub region_val: ghost fn(Nat) -> Option<Val>,
    /// Packed `Nat` bitset of currently frozen (shared read-only) token regions.
    pub frozen: Nat,
    /// World interaction trace matching Core's `CoreTrace`.
    pub trace: CoreTrace,
}

impl MirSt {
    /// Initial empty MIR state carrying world trace `tr` (`Machine.MirSt.ofTrace`).
    #[kernel("Machine.MirSt.ofTrace")]
    pub fn of_trace(tr: CoreTrace) -> MirSt;

    /// Updates a single memory address `addr` in `self` to `v` (`Machine.MirSt.writeCell`).
    #[kernel("Machine.MirSt.writeCell")]
    pub fn write_cell(self, addr: Nat, v: Val) -> MirSt;

    /// Marks token region `r_bit` as frozen (shared read-only) in `self.frozen` (`Machine.MirSt.freezeRegion`).
    #[kernel("Machine.MirSt.freezeRegion")]
    pub fn freeze_region(self, r_bit: Nat) -> MirSt;

    /// Thaws token region `r_bit` back to exclusive mutable access when all derived slices are dead
    /// (`bits_disjoint(live_after, derived_slices)`; `Machine.MirSt.thawRegion`).
    #[kernel("Machine.MirSt.thawRegion")]
    pub fn thaw_region(
        self,
        r_bit: Nat,
        live_after: Nat,
        derived_slices: Nat,
    ) -> Option<MirSt>;
}

/// Guard checked before mutating region `r_bit`: refuses any write while `r_bit` is frozen
/// (`Machine.mirWriteAllowed`).
#[kernel("Machine.mirWriteAllowed")]
pub ghost fn mir_write_allowed(st: MirSt, r_bit: Nat) -> bool;

/// MIR function specification carrying the LIR register-type side table and `MachIface` metadata
/// (`Machine.MirFunSpec`).
#[kernel("Machine.MirFunSpec")]
pub ghost struct MirFunSpec {
    /// Entry parameter arity.
    pub arity: Nat,
    /// Return value arity.
    pub ret_arity: Nat,
    /// LIR-style register-type side table indexed by virtual register / slot ID.
    pub reg_tys: Radix<MirRegTy>,
    /// Entry `requires` clauses inherited from Core for `DialectReq::req`.
    pub pre_clauses: Seq<Clause>,
    /// Packed `Nat` region footprint bitmask written by this function.
    pub footprint: Nat,
    /// Local stack frame size in bytes.
    pub stack_bytes: Nat,
}

// ============================================================================
// 2. Ghost MIR Operations & Dialect `MirD<Wo, X>` (`CoreMir.lean`)
// ============================================================================

/// Straight-line operations of the MIR dialect (`Machine.MirOp`):
/// 64-bit word arithmetic, checked `trap_if` ops (`Chk`, `Narrow`, `Index`, `Update`, `SubSlice`),
/// comparisons, conversions, frame-slot aggregate updates, pointer loads/stores, frozen slices,
/// token operations, and `#[ext_op]` calls.
#[kernel("Machine.MirOp")]
pub ghost enum MirOp {
    /// Total wrapping binary word arithmetic, bitwise, or shift operation.
    Wrap(Bin, W, PrimKey),
    /// Checked binary word arithmetic or shift (lowers to checked `trap_if` overflow/div-zero test).
    Chk(Bin, Sg, W),
    /// Total machine-word comparison yielding `MirVal::Bool`.
    Cmp(CmpRel, Sg, W),
    /// Lossless zero or sign extension from `w_from` to `w_to`.
    Widen(Sg, W, W),
    /// Low-bit truncation from `w_from` to `w_to`.
    Trunc(W, W),
    /// Checked narrowing conversion (`trap_if` out of target range).
    Narrow(Sg, W, Sg, W),
    /// Bitwise complement on width `W`.
    Not(W),
    /// Boolean negation.
    BNot,
    /// Total branchless conditional selection.
    Select,
    /// Aggregate slot construction `(agg_ty, variant_tag)`.
    Make(Nat, Nat),
    /// Non-linear aggregate field load at field index `idx`.
    Get(Nat),
    /// Linear aggregate field extraction at field index `idx`.
    Take(Nat),
    /// Enum discriminant tag load.
    Tag,
    /// In-place aggregate field store (`SetField` via consumed ownership).
    SetField(Nat),
    /// Small fixed-array splat.
    ArrSplat(Nat),
    /// Checked array/slice element load (`trap_if` out of bounds).
    Index,
    /// Unchecked array/slice element load (after `NoTrap` check elision).
    IndexU,
    /// Checked in-place array element store (`trap_if` out of bounds).
    Update,
    /// Unchecked in-place array element store (after `NoTrap` check elision).
    UpdateU,
    /// Array/slice length query.
    Len,
    /// Checked sub-slice (`trap_if` invalid range).
    SubSlice,
    /// Flat-memory pointer load at element type index `ty`.
    Load(Nat),
    /// Flat-memory pointer store at element type index `ty`.
    Store(Nat),
    /// Wrapping 64-bit pointer offset at element type index `ty`.
    PtrAdd(Nat),
    /// Linear permission token manipulation (erased after Core->MIR bridge).
    TokOp(TokPrim),
    /// Zero-copy fat `(ptr, len)` slice view over a frozen token region.
    SliceOf(Nat),
    /// Materializes a 64-bit code symbol pointer `MirVal::Fn(fid)`.
    FnRef(FunId),
    /// Userland `#[ext_op(def)]` extension operation identified by `OpKey`.
    Ext(OpKey),
}

/// Maps every `MirOp` into its corresponding Core operation (`Machine.mirOpToCoreOp`).
#[kernel("Machine.mirOpToCoreOp")]
pub ghost fn mir_op_to_core_op(op: MirOp) -> CoreOp;

/// Maps every `MirOp` into `pcb::sim::rule::SymOp` (`Machine.mirOpToSymOp`).
#[kernel("Machine.mirOpToSymOp")]
pub open(pub) ghost fn mir_op_to_sym_op(op: MirOp) -> SymOp;

/// Operational step of one MIR instruction over `MirVal` and `MirSt` (`Machine.mirStepOp`).
#[kernel("Machine.mirStepOp")]
pub ghost fn mir_step_op<X: Exts>(
    op: MirOp,
    args: Seq<MirVal>,
    st: MirSt,
) -> Step<MirVal, MirSt>;

/// Branch condition test for `MirD` (`MirVal::Bool(b)` -> `Some(b)`).
pub open(pub) ghost fn mir_test(v: MirVal) -> Option<bool> {
    match v {
        MirVal::Bool(b) => Option::Some(b),
        _ => Option::None,
    }
}

/// Switch scrutinee key extraction for `MirD` (`MirVal::Word64(_, n)` or `MirVal::Agg(tg, _)`).
pub open(pub) ghost fn mir_key(v: MirVal) -> Option<Nat> {
    match v {
        MirVal::Word64(_, n) => Option::Some(n),
        MirVal::Agg(tg, _) => Option::Some(tg),
        _ => Option::None,
    }
}

/// Indirect call target extraction for `MirD` (`MirVal::Fn(fid)` -> `Some(fid)`).
pub open(pub) ghost fn mir_fn_target(v: MirVal) -> Option<FunId> {
    match v {
        MirVal::Fn(fid) => Option::Some(fid),
        _ => Option::None,
    }
}

/// Foreign / world call transition for `MirD`, projecting arguments to Core `Val`s, querying
/// `Wo::answer`, appending one `TraceEvent` to `st.trace`, and embedding the returned values.
pub open(pub) ghost fn mir_ext_call<Wo: Oracle>(
    eid: ExternId,
    args: Seq<MirVal>,
    st: MirSt,
) -> Step<MirVal, MirSt> {
    let c_args = seq_map(args, project_mir_val);
    let ans = Wo::answer(st.trace, eid, c_args);
    let ev = TraceEvent {
        ext: eid,
        args: Vals::of_seq(c_args),
        answer: Vals::of_seq(ans),
    };
    Step::Next(seq_map(ans, embed_core_val), MirSt { trace: st.trace.push(ev), ..st })
}

/// The MIR dialect parameterized by world `Oracle` `Wo` and extension table `X`
/// (`Machine.MirD`).
#[kernel("Machine.MirD")]
pub ghost struct MirD<Wo: Oracle, X: Exts>;

impl<Wo: Oracle, X: Exts> GhostDialect for MirD<Wo, X> {
    type Val = MirVal;
    type St = MirSt;
    type Op = MirOp;
    type Ty = MirRegTy;
    type Spec = MirFunSpec;

    open(pub) fn op(o: MirOp, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        mir_step_op::<X>(o, args, s)
    }

    open(pub) fn test(v: MirVal) -> Option<bool> {
        mir_test(v)
    }

    open(pub) fn key(v: MirVal) -> Option<Nat> {
        mir_key(v)
    }

    open(pub) fn fn_target(v: MirVal) -> Option<FunId> {
        mir_fn_target(v)
    }

    open(pub) fn ext_call(ext: ExternId, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        mir_ext_call::<Wo>(ext, args, s)
    }
}

impl<Wo: Oracle, X: Exts> DialectReq for MirD<Wo, X> {
    open(pub) fn req(spec: MirFunSpec, args: Seq<MirVal>, st: MirSt) -> Prop {
        eval_pre_clauses(spec.pre_clauses, seq_map(args, project_mir_val), st.trace)
    }
}

impl<Wo: Oracle, X: Exts> DialectBoundary for MirD<Wo, X> {
    open(pub) fn entry_repr(
        i: &MachIface,
        _f: FunId,
        args: Seq<MirVal>,
        st: MirSt,
        abs_args: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        list_rel2(mir_val_matches_core, abs_args, args)
            && st.trace == abs_tr
            && args.len() == i.arity
            && eval_pre_clauses(i.pre_clauses, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &MachIface,
        _f: FunId,
        _init_args: Seq<MirVal>,
        _init_st: MirSt,
        ret_vals: Seq<MirVal>,
        st1: MirSt,
        abs_ret: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        list_rel2(mir_val_matches_core, abs_ret, ret_vals)
            && st1.trace == abs_tr
            && ret_vals.len() == i.ret_arity
    }

    open(pub) fn may_exhaust() -> bool {
        false
    }

    open(pub) fn spec_matches_iface(fd: &Fun<MirD<Wo, X>>, i: &MachIface) -> Prop {
        fd.arity == i.arity && fd.spec.pre_clauses == i.pre_clauses
    }

    #[kernel("Machine.mirDialectBoundary")]
    law entry_implies_req(
        fd: &Fun<MirD<Wo, X>>,
        i: &MachIface,
        f: FunId,
        args: Seq<MirVal>,
        s: MirSt,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    );
}

impl<Wo: Oracle, X: Exts> Composes for MirD<Wo, X> {
    #[kernel("Machine.mirComposes")]
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface);
}

// ============================================================================
// 3. Executable MIR Mirrors (`ir::Dialect`) & Register-Type Side Table
// ============================================================================

/// Executable mirror of `MirRegTy` quoting directly to `Machine.MirRegTy`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(MirRegTy)]
pub enum MirRegTyX {
    /// Zero-sized unit slot.
    UnitTy,
    /// Boolean scalar slot (`0` or `1` in a 64-bit register).
    BoolTy,
    /// Canonical `W`-bit integer held in a 64-bit register.
    Word(WX),
    /// 64-bit memory pointer (never conflated with `Word(W::W64)`).
    Ptr,
    /// 64-bit code symbol pointer.
    FnPtr,
    /// Fat `(ptr, len)` shared slice value.
    Slice,
    /// Frame/aggregate slot of `u32` bytes.
    AggSlot(u32),
    /// Fixed-array frame slot of `u32` bytes.
    ArrSlot(u32),
    /// Erased linear ghost permission token.
    Erased,
}

impl MirRegTyX {
    /// Whether this register class holds a memory or code pointer (`Ptr` or `FnPtr`).
    pub open(pub) fn is_pointer(self) -> (ok: bool)
        ensures ok <==> (self == MirRegTyX::Ptr || self == MirRegTyX::FnPtr)
    {
        match self {
            MirRegTyX::Ptr | MirRegTyX::FnPtr => true,
            _ => false,
        }
    }

    /// Whether this register class holds an integer machine word (`Word(_)`).
    pub open(pub) fn is_word(self) -> (ok: bool)
        ensures ok <==> (match self { MirRegTyX::Word(_) => true, _ => false })
    {
        match self {
            MirRegTyX::Word(_) => true,
            _ => false,
        }
    }

    /// Extracts the canonical word width `WX` when `self` is `MirRegTyX::Word(w)`.
    pub open(pub) fn word_width(self) -> (w: Option<WX>)
        ensures w.is_some() <==> self.is_word()
    {
        match self {
            MirRegTyX::Word(w) => Option::Some(w),
            _ => Option::None,
        }
    }

    /// Whether this register class occupies a stack/frame aggregate or array slot.
    pub open(pub) fn is_frame_slot(self) -> (ok: bool)
        ensures ok <==> (match self { MirRegTyX::AggSlot(_) | MirRegTyX::ArrSlot(_) => true, _ => false })
    {
        match self {
            MirRegTyX::AggSlot(_) | MirRegTyX::ArrSlot(_) => true,
            _ => false,
        }
    }

    /// Byte size of a frame/aggregate/array slot, or `8` for scalar registers and `16` for slices.
    pub open(pub) fn storage_bytes(self) -> (n: u32)
        ensures self == MirRegTyX::Erased ==> n == 0u32
    {
        match self {
            MirRegTyX::UnitTy | MirRegTyX::Erased => 0u32,
            MirRegTyX::BoolTy => 1u32,
            MirRegTyX::Word(w) => w.bytes(),
            MirRegTyX::Ptr | MirRegTyX::FnPtr => 8u32,
            MirRegTyX::Slice => 16u32,
            MirRegTyX::AggSlot(sz) | MirRegTyX::ArrSlot(sz) => sz,
        }
    }
}

/// Executable mirror of `MirVal` quoting directly to `Machine.MirVal`.
#[derive(Clone, Eq, Quote)]
#[quote_of(MirVal)]
pub enum MirValX {
    /// Zero-sized unit literal.
    Unit,
    /// Boolean literal.
    Bool(bool),
    /// 64-bit word holding logical `WX`-bit unsigned pattern.
    Word64(WX, u64),
    /// 64-bit raw pointer literal.
    Ptr(u64),
    /// Code symbol pointer literal.
    Fn(FunIdX),
    /// Aggregate literal `(discr, fields)` quoting to `ValRadix`.
    Agg(u64, Vec<ValX>),
    /// Array literal quoting to `ValRadix`.
    Arr(Vec<ValX>),
    /// Frozen `(ptr, len)` fat slice literal quoting to `ValRadix`.
    Slice(u64, u64, Vec<ValX>),
    /// Erased ghost token literal.
    TokRef(Box<TokX>),
}

impl Drop for MirValX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            MirValX::Agg(_, fields) => {
                let _ = fields;
            }
            MirValX::Arr(elems) => {
                let _ = elems;
            }
            MirValX::Slice(_, _, elems) => {
                let _ = elems;
            }
            MirValX::TokRef(tok) => {
                let _ = tok;
            }
            _ => {}
        }
    }
}

impl MirValX {
    /// Constructs a canonical 64-bit word literal of width `WX::W64`.
    pub open(pub) fn u64_lit(n: u64) -> (v: MirValX)
        ensures v == MirValX::Word64(WX::W64, n)
    {
        MirValX::Word64(WX::W64, n)
    }

    /// Constructs a canonical `w`-bit word literal inside a 64-bit MIR register.
    pub open(pub) fn word(w: WX, n: u64) -> (v: MirValX)
        ensures v == MirValX::Word64(w, n)
    {
        MirValX::Word64(w, n)
    }

    /// Extracts the 64-bit word payload when `self` is `MirValX::Word64(_, n)`.
    pub open(pub) fn as_word64(&self) -> (out: Option<(WX, u64)>)
        ensures match self {
            MirValX::Word64(w, n) => out == Option::Some((*w, *n)),
            _ => out == Option::None,
        }
    {
        match self {
            MirValX::Word64(w, n) => Option::Some((*w, *n)),
            _ => Option::None,
        }
    }

    /// Extracts the 64-bit address when `self` is `MirValX::Ptr(p)`.
    pub open(pub) fn as_ptr(&self) -> (out: Option<u64>)
        ensures match self {
            MirValX::Ptr(p) => out == Option::Some(*p),
            _ => out == Option::None,
        }
    {
        match self {
            MirValX::Ptr(p) => Option::Some(*p),
            _ => Option::None,
        }
    }
}

/// Executable mirror of `MirOp` quoting directly to `Machine.MirOp`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(MirOp)]
pub enum MirOpX {
    /// Wrapping binary word arithmetic, bitwise, or shift op.
    Wrap(BinX, WX, PrimKeyX),
    /// Checked binary word arithmetic or shift (lowers to checked `trap_if`).
    Chk(BinX, SgX, WX),
    /// Total word comparison.
    Cmp(CmpRelX, SgX, WX),
    /// Lossless zero or sign extension.
    Widen(SgX, WX, WX),
    /// Low-bit truncation.
    Trunc(WX, WX),
    /// Checked narrowing (`trap_if` out of range).
    Narrow(SgX, WX, SgX, WX),
    /// Bitwise complement.
    Not(WX),
    /// Boolean negation.
    BNot,
    /// Branchless conditional selection.
    Select,
    /// Aggregate slot construction `(agg_ty, variant_tag)`.
    Make(u32, u64),
    /// Non-linear aggregate field load.
    Get(u32),
    /// Linear aggregate field extraction.
    Take(u32),
    /// Enum discriminant tag load.
    Tag,
    /// In-place aggregate field store.
    SetField(u32),
    /// Small fixed-array splat.
    ArrSplat(u32),
    /// Checked array/slice element load (`trap_if` out of bounds).
    Index,
    /// Unchecked array/slice element load.
    IndexU,
    /// Checked in-place array element store (`trap_if` out of bounds).
    Update,
    /// Unchecked in-place array element store.
    UpdateU,
    /// Array/slice length query.
    Len,
    /// Checked sub-slice (`trap_if` invalid range).
    SubSlice,
    /// Flat-memory pointer load at type index `u32`.
    Load(u32),
    /// Flat-memory pointer store at type index `u32`.
    Store(u32),
    /// Wrapping 64-bit pointer offset at type index `u32`.
    PtrAdd(u32),
    /// Linear permission token manipulation.
    TokOp(TokPrimX),
    /// Zero-copy fat `(ptr, len)` slice view over a frozen token region.
    SliceOf(u32),
    /// Code symbol pointer literal.
    FnRef(FunIdX),
    /// Userland `#[ext_op(def)]` extension operation.
    Ext(OpKeyX),
}

impl MirOpX {
    /// Whether `self` is a pure single-result op matching `Machine.mirIsPureB`.
    pub open(pub) fn is_pure(self) -> (ok: bool)
        ensures ok ==> !self.has_trap_if()
    {
        match self {
            MirOpX::Wrap(_, _, _)
            | MirOpX::Cmp(_, _, _)
            | MirOpX::Widen(_, _, _)
            | MirOpX::Trunc(_, _)
            | MirOpX::Not(_)
            | MirOpX::BNot
            | MirOpX::Select
            | MirOpX::Make(_, _)
            | MirOpX::Get(_)
            | MirOpX::Tag
            | MirOpX::SetField(_)
            | MirOpX::ArrSplat(_)
            | MirOpX::IndexU
            | MirOpX::UpdateU
            | MirOpX::Len
            | MirOpX::PtrAdd(_)
            | MirOpX::FnRef(_) => true,
            _ => false,
        }
    }

    /// Whether `self` carries a synchronous `trap_if` check requiring a numbered `Fun.sites` entry.
    pub open(pub) fn has_trap_if(self) -> (ok: bool)
        ensures ok <==> (match self {
            MirOpX::Chk(_, _, _)
            | MirOpX::Narrow(_, _, _, _)
            | MirOpX::Index
            | MirOpX::Update
            | MirOpX::SubSlice => true,
            _ => false,
        })
    {
        match self {
            MirOpX::Chk(_, _, _)
            | MirOpX::Narrow(_, _, _, _)
            | MirOpX::Index
            | MirOpX::Update
            | MirOpX::SubSlice => true,
            _ => false,
        }
    }

    /// Whether `self` accesses flat memory or frame slots (`Load`, `Store`, `SliceOf`, `SetField`,
    /// `Update`, `UpdateU`, `Index`, `IndexU`).
    pub open(pub) fn touches_memory(self) -> (ok: bool)
        ensures ok <==> (match self {
            MirOpX::Load(_)
            | MirOpX::Store(_)
            | MirOpX::SliceOf(_)
            | MirOpX::SetField(_)
            | MirOpX::Update
            | MirOpX::UpdateU
            | MirOpX::Index
            | MirOpX::IndexU => true,
            _ => false,
        })
    {
        match self {
            MirOpX::Load(_)
            | MirOpX::Store(_)
            | MirOpX::SliceOf(_)
            | MirOpX::SetField(_)
            | MirOpX::Update
            | MirOpX::UpdateU
            | MirOpX::Index
            | MirOpX::IndexU => true,
            _ => false,
        }
    }
}

/// Executable mirror of `MirFunSpec` quoting directly to `Machine.MirFunSpec`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(MirFunSpec)]
pub struct MirFunSpecX {
    /// Entry parameter arity.
    pub arity: u32,
    /// Return value arity.
    pub ret_arity: u32,
    /// Dense LIR-style virtual-register type side table (`vreg_id -> MirRegTyX`).
    pub reg_tys: RadixX<MirRegTyX>,
    /// Entry `requires` clauses inherited from Core.
    pub pre_clauses: Vec<ClauseX>,
    /// Packed callee memory write footprint bitset.
    pub footprint: BitSet,
    /// Certified local stack frame byte size.
    pub stack_bytes: u64,
}

impl Drop for MirFunSpecX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MirFunSpecX {
            arity: _,
            ret_arity: _,
            reg_tys,
            pre_clauses,
            footprint,
            stack_bytes: _,
        } = self;
        let _ = (reg_tys, pre_clauses, footprint);
    }
}

impl MirFunSpecX {
    /// Constructs an empty `MirFunSpecX` with entry `arity` and return `ret_arity`.
    pub fn empty(arity: u32, ret_arity: u32) -> (s: MirFunSpecX)
        ensures s.arity == arity
            && s.ret_arity == ret_arity
            && s.reg_tys.len() == 0usize
            && s.stack_bytes == 0u64
    {
        MirFunSpecX {
            arity,
            ret_arity,
            reg_tys: RadixX::new(),
            pre_clauses: Vec::new(),
            footprint: BitSet::empty(),
            stack_bytes: 0u64,
        }
    }

    /// Looks up the side-table register type of virtual register `vreg`.
    pub fn reg_ty(&self, vreg: u32) -> (r: Option<MirRegTyX>)
        ensures r.is_some() <==> ((vreg as usize) < self.reg_tys.len())
    {
        match self.reg_tys.get(vreg as usize) {
            Option::Some(ty) => Option::Some(*ty),
            Option::None => Option::None,
        }
    }

    /// Appends a new virtual register type `ty` to the side table and returns its dense index.
    pub fn push_reg_ty(&mut self, ty: MirRegTyX) -> (vreg: u32) with Alloc
        requires self.reg_tys.len() < (u32::MAX as usize)
        ensures (vreg as usize) == old(self).reg_tys.len()
        ensures self.reg_tys.len() == old(self).reg_tys.len() + 1usize
    {
        let idx = self.reg_tys.push(ty);
        u32::truncate(idx)
    }
}

/// Connects parameterized ghost `MirD<Wo, X>` to its executable MIR mirrors (`ir::dialect::Dialect`).
impl<Wo: Oracle, X: Exts> ExecDialect for MirD<Wo, X> {
    type ValX = MirValX;
    type OpX = MirOpX;
    type TyX = MirRegTyX;
    type SpecX = MirFunSpecX;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "mir"
    {
        "mir"
    }
}

/// Concrete MIR executable dialect tag over `DefaultOracle` and `EmptyExts`,
/// symmetric with `ir::dialect::CoreDX` so untrusted MIR passes avoid generic `<Wo, X>` noise.
#[derive(Copy, Clone, Eq, Default)]
pub struct MirDX;

impl GhostDialect for MirDX {
    type Val = MirVal;
    type St = MirSt;
    type Op = MirOp;
    type Ty = MirRegTy;
    type Spec = MirFunSpec;

    open(pub) fn op(o: MirOp, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        mir_step_op::<EmptyExts>(o, args, s)
    }

    open(pub) fn test(v: MirVal) -> Option<bool> {
        mir_test(v)
    }

    open(pub) fn key(v: MirVal) -> Option<Nat> {
        mir_key(v)
    }

    open(pub) fn fn_target(v: MirVal) -> Option<FunId> {
        mir_fn_target(v)
    }

    open(pub) fn ext_call(ext: ExternId, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        mir_ext_call::<DefaultOracle>(ext, args, s)
    }
}

impl DialectReq for MirDX {
    open(pub) fn req(spec: MirFunSpec, args: Seq<MirVal>, st: MirSt) -> Prop {
        eval_pre_clauses(spec.pre_clauses, seq_map(args, project_mir_val), st.trace)
    }
}

impl DialectBoundary for MirDX {
    open(pub) fn entry_repr(
        i: &MachIface,
        _f: FunId,
        args: Seq<MirVal>,
        st: MirSt,
        abs_args: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        list_rel2(mir_val_matches_core, abs_args, args)
            && st.trace == abs_tr
            && args.len() == i.arity
            && eval_pre_clauses(i.pre_clauses, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &MachIface,
        _f: FunId,
        _init_args: Seq<MirVal>,
        _init_st: MirSt,
        ret_vals: Seq<MirVal>,
        st1: MirSt,
        abs_ret: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        list_rel2(mir_val_matches_core, abs_ret, ret_vals)
            && st1.trace == abs_tr
            && ret_vals.len() == i.ret_arity
    }

    open(pub) fn may_exhaust() -> bool {
        false
    }

    open(pub) fn spec_matches_iface(fd: &Fun<MirDX>, i: &MachIface) -> Prop {
        fd.arity == i.arity && fd.spec.pre_clauses == i.pre_clauses
    }

    law entry_implies_req(fd, i, f, args, s, abs_args, tr)
        by crush([MirDX::spec_matches_iface, MirDX::entry_repr, MirDX::req]);
}

impl Composes for MirDX {
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface) {
        by crush([
            composes_of_realizable_det::<A, MirDX, B>(i),
            MirDX::may_exhaust,
            MirDX::entry_repr,
            MirDX::ret_repr,
        ])
    }
}

impl ExecDialect for MirDX {
    type ValX = MirValX;
    type OpX = MirOpX;
    type TyX = MirRegTyX;
    type SpecX = MirFunSpecX;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "mir"
    {
        "mir"
    }
}

// ============================================================================
// 4. LIR-Style Register-Type Side-Table Checker
// ============================================================================

/// Diagnostic error returned by the untrusted MIR register-type side-table checker.
#[derive(Copy, Clone, Eq, Hash)]
pub enum MirRegCheckErr {
    /// Operand class mismatches the instruction's required class (for example integer passed as pointer).
    ClassMismatch { pt: Pt, operand_ix: u32, expected: MirRegTyX, found: MirRegTyX },
    /// Checked `trap_if` op (`Chk`, `Narrow`, `Index`, `Update`, `SubSlice`) has no entry in `Fun.sites`.
    MissingTrapSite { pt: Pt },
    /// Pointer arithmetic or load/store attempted on a non-pointer operand.
    NonPointerBase { pt: Pt, found: MirRegTyX },
    /// Register-type side table is missing an entry for virtual register `vreg`.
    MissingRegTy { vreg: u32 },
}

/// Infers the register class of a MIR inline literal value.
fn mir_val_reg_ty(v: &MirValX) -> MirRegTyX {
    match v {
        MirValX::Unit => MirRegTyX::UnitTy,
        MirValX::Bool(_) => MirRegTyX::BoolTy,
        MirValX::Word64(w, _) => MirRegTyX::Word(*w),
        MirValX::Ptr(_) => MirRegTyX::Ptr,
        MirValX::Fn(_) => MirRegTyX::FnPtr,
        MirValX::Agg(_, _) => MirRegTyX::AggSlot(0u32),
        MirValX::Arr(_) => MirRegTyX::ArrSlot(0u32),
        MirValX::Slice(_, _, _) => MirRegTyX::Slice,
        MirValX::TokRef(_) => MirRegTyX::Erased,
    }
}

/// Resolves the MIR register class of `opnd` within `blk` using prior instruction output classes
/// `res_tys` and the function's `MirFunSpecX` side table.
fn resolve_mir_opnd_ty<
    D: ExecDialect<ValX = MirValX, OpX = MirOpX, TyX = MirRegTyX, SpecX = MirFunSpecX>,
>(
    spec: &MirFunSpecX,
    blk: &Block<D>,
    res_tys: &[MirRegTyX],
    opnd: &Opnd<D>,
) -> Result<MirRegTyX, MirRegCheckErr> {
    match opnd {
        Opnd::Param(k) => match blk.params.get(*k as usize) {
            Option::Some(ty) => Result::Ok(*ty),
            Option::None => match spec.reg_ty(*k) {
                Option::Some(ty) => Result::Ok(ty),
                Option::None => Result::Err(MirRegCheckErr::MissingRegTy { vreg: *k }),
            },
        },
        Opnd::Res(k) => match res_tys.get(*k as usize) {
            Option::Some(ty) => Result::Ok(*ty),
            Option::None => match spec.reg_ty(*k) {
                Option::Some(ty) => Result::Ok(ty),
                Option::None => Result::Err(MirRegCheckErr::MissingRegTy { vreg: *k }),
            },
        },
        Opnd::Lit(v) => Result::Ok(mir_val_reg_ty(v)),
    }
}

/// Checks LIR-style register-type side-table discipline across every block and instruction of `f`:
/// pointers stay strictly separated from integers, word widths match their
/// operations, frame-slot ops target `AggSlot`/`ArrSlot`, and every `trap_if` op has a `Fun.sites` entry.
pub fn check_mir_reg_types<D: ExecDialect<ValX = MirValX, OpX = MirOpX, TyX = MirRegTyX, SpecX = MirFunSpecX>>(
    f: &FunArena<D>,
) -> (res: Result<(), MirRegCheckErr>) with Alloc
    requires tree_entries_sorted(f.blocks.view()) && tree_entries_sorted(f.sites.view())
    ensures true
{
    let blk_entries = f.blocks.as_slice();
    for bi in 0usize..blk_entries.len() {
        let blk_id = blk_entries[bi].0;
        let blk = &blk_entries[bi].1;
        let mut res_tys: Vec<MirRegTyX> = Vec::new();
        for ai in 0usize..blk.body.len() {
            let pt = Pt::new(blk_id, u32::truncate(ai));
            let inst = &blk.body[ai].0;
            let out_tys = blk.body[ai].1.as_slice();
            match inst {
                Inst::Op(op, args) => {
                    if op.has_trap_if() && f.site_of(pt).is_none() {
                        return Result::Err(MirRegCheckErr::MissingTrapSite { pt });
                    }
                    let mut arg_tys: Vec<MirRegTyX> = Vec::with_capacity(args.len());
                    for oi in 0usize..args.len() {
                        let ty = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &args[oi])?;
                        arg_tys.push(ty);
                    }
                    match *op {
                        MirOpX::Wrap(bin, w, _)
                        | MirOpX::Chk(bin, _, w) => {
                            let expected = MirRegTyX::Word(w);
                            let is_shift = bin == BinX::Shl || bin == BinX::Shr;
                            for oi in 0usize..arg_tys.len() {
                                if is_shift && oi == 1usize {
                                    if !arg_tys[oi].is_word() {
                                        return Result::Err(MirRegCheckErr::ClassMismatch {
                                            pt,
                                            operand_ix: u32::truncate(oi),
                                            expected: MirRegTyX::Word(WX::W32),
                                            found: arg_tys[oi],
                                        });
                                    }
                                } else if arg_tys[oi] != expected {
                                    return Result::Err(MirRegCheckErr::ClassMismatch {
                                        pt,
                                        operand_ix: u32::truncate(oi),
                                        expected,
                                        found: arg_tys[oi],
                                    });
                                }
                            }
                        }
                        MirOpX::Cmp(rel, _, w) => {
                            let expected = MirRegTyX::Word(w);
                            let both_bool = arg_tys.len() == 2usize
                                && arg_tys[0usize] == MirRegTyX::BoolTy
                                && arg_tys[1usize] == MirRegTyX::BoolTy
                                && (rel == CmpRelX::Eq || rel == CmpRelX::Ne);
                            if !both_bool {
                                for oi in 0usize..arg_tys.len() {
                                    if arg_tys[oi] != expected {
                                        return Result::Err(MirRegCheckErr::ClassMismatch {
                                            pt,
                                            operand_ix: u32::truncate(oi),
                                            expected,
                                            found: arg_tys[oi],
                                        });
                                    }
                                }
                            }
                        }
                        MirOpX::Widen(_, w_from, _)
                        | MirOpX::Trunc(w_from, _)
                        | MirOpX::Narrow(_, w_from, _, _)
                        | MirOpX::Not(w_from) => {
                            if !arg_tys.is_empty() && arg_tys[0usize] != MirRegTyX::Word(w_from) {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 0u32,
                                    expected: MirRegTyX::Word(w_from),
                                    found: arg_tys[0usize],
                                });
                            }
                        }
                        MirOpX::BNot => {
                            if !arg_tys.is_empty() && arg_tys[0usize] != MirRegTyX::BoolTy {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 0u32,
                                    expected: MirRegTyX::BoolTy,
                                    found: arg_tys[0usize],
                                });
                            }
                        }
                        MirOpX::Select => {
                            if !arg_tys.is_empty() && arg_tys[0usize] != MirRegTyX::BoolTy {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 0u32,
                                    expected: MirRegTyX::BoolTy,
                                    found: arg_tys[0usize],
                                });
                            }
                            if arg_tys.len() >= 3usize && arg_tys[1usize] != arg_tys[2usize] {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 2u32,
                                    expected: arg_tys[1usize],
                                    found: arg_tys[2usize],
                                });
                            }
                        }
                        MirOpX::Load(_) | MirOpX::Store(_) | MirOpX::PtrAdd(_) => {
                            if !arg_tys.is_empty() && arg_tys[0usize] != MirRegTyX::Ptr {
                                return Result::Err(MirRegCheckErr::NonPointerBase {
                                    pt,
                                    found: arg_tys[0usize],
                                });
                            }
                            if match *op { MirOpX::PtrAdd(_) => true, _ => false }
                                && arg_tys.len() >= 2usize
                                && !arg_tys[1usize].is_word()
                            {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 1u32,
                                    expected: MirRegTyX::Word(WX::W64),
                                    found: arg_tys[1usize],
                                });
                            }
                        }
                        MirOpX::SliceOf(_) => {
                            if !arg_tys.is_empty() && arg_tys[0usize] != MirRegTyX::Ptr {
                                return Result::Err(MirRegCheckErr::NonPointerBase {
                                    pt,
                                    found: arg_tys[0usize],
                                });
                            }
                            if arg_tys.len() >= 2usize && !arg_tys[1usize].is_word() {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 1u32,
                                    expected: MirRegTyX::Word(WX::W64),
                                    found: arg_tys[1usize],
                                });
                            }
                        }
                        MirOpX::Tag => {
                            if !arg_tys.is_empty() {
                                let valid_tag = arg_tys[0usize].is_frame_slot()
                                    || arg_tys[0usize].is_word()
                                    || arg_tys[0usize] == MirRegTyX::BoolTy;
                                if !valid_tag {
                                    return Result::Err(MirRegCheckErr::ClassMismatch {
                                        pt,
                                        operand_ix: 0u32,
                                        expected: MirRegTyX::AggSlot(0u32),
                                        found: arg_tys[0usize],
                                    });
                                }
                            }
                        }
                        MirOpX::Get(_) | MirOpX::Take(_) | MirOpX::SetField(_) => {
                            if !arg_tys.is_empty()
                                && !arg_tys[0usize].is_frame_slot()
                                && arg_tys[0usize] != MirRegTyX::Ptr
                            {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 0u32,
                                    expected: MirRegTyX::AggSlot(0u32),
                                    found: arg_tys[0usize],
                                });
                            }
                        }
                        MirOpX::Index
                        | MirOpX::IndexU
                        | MirOpX::Update
                        | MirOpX::UpdateU
                        | MirOpX::Len
                        | MirOpX::SubSlice => {
                            if !arg_tys.is_empty() {
                                let valid_container = match arg_tys[0usize] {
                                    MirRegTyX::ArrSlot(_)
                                    | MirRegTyX::Slice
                                    | MirRegTyX::AggSlot(_)
                                    | MirRegTyX::Ptr
                                    | MirRegTyX::Word(WX::W64) => true,
                                    _ => false,
                                };
                                if !valid_container {
                                    return Result::Err(MirRegCheckErr::ClassMismatch {
                                        pt,
                                        operand_ix: 0u32,
                                        expected: MirRegTyX::Slice,
                                        found: arg_tys[0usize],
                                    });
                                }
                            }
                            if match *op {
                                MirOpX::Index | MirOpX::IndexU | MirOpX::Update | MirOpX::UpdateU => true,
                                _ => false,
                            } && arg_tys.len() >= 2usize
                                && !arg_tys[1usize].is_word()
                            {
                                return Result::Err(MirRegCheckErr::ClassMismatch {
                                    pt,
                                    operand_ix: 1u32,
                                    expected: MirRegTyX::Word(WX::W64),
                                    found: arg_tys[1usize],
                                });
                            }
                        }
                        MirOpX::Make(_, _)
                        | MirOpX::ArrSplat(_)
                        | MirOpX::TokOp(_)
                        | MirOpX::FnRef(_)
                        | MirOpX::Ext(_) => {}
                    }
                }
                Inst::Call(_, args) => {
                    for oi in 0usize..args.len() {
                        let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &args[oi])?;
                    }
                }
                Inst::CallInd(target, args) => {
                    let tgt_ty = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), target)?;
                    if tgt_ty != MirRegTyX::FnPtr {
                        return Result::Err(MirRegCheckErr::ClassMismatch {
                            pt,
                            operand_ix: 0u32,
                            expected: MirRegTyX::FnPtr,
                            found: tgt_ty,
                        });
                    }
                    for oi in 0usize..args.len() {
                        let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &args[oi])?;
                    }
                }
            }
            for ri in 0usize..out_tys.len() {
                res_tys.push(out_tys[ri]);
            }
        }
        let term_pt = Pt::new(blk_id, u32::truncate(blk.body.len()));
        match &blk.term {
            Term::Jump(edge) => {
                for oi in 0usize..edge.args.len() {
                    let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &edge.args[oi])?;
                }
            }
            Term::Branch(cond, t_edge, f_edge) => {
                let c_ty = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), cond)?;
                if c_ty != MirRegTyX::BoolTy {
                    return Result::Err(MirRegCheckErr::ClassMismatch {
                        pt: term_pt,
                        operand_ix: 0u32,
                        expected: MirRegTyX::BoolTy,
                        found: c_ty,
                    });
                }
                for oi in 0usize..t_edge.args.len() {
                    let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &t_edge.args[oi])?;
                }
                for oi in 0usize..f_edge.args.len() {
                    let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &f_edge.args[oi])?;
                }
            }
            Term::Switch(scrut, cases, def_edge) => {
                let s_ty = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), scrut)?;
                let valid_scrut = s_ty.is_word() || s_ty.is_frame_slot();
                if !valid_scrut {
                    return Result::Err(MirRegCheckErr::ClassMismatch {
                        pt: term_pt,
                        operand_ix: 0u32,
                        expected: MirRegTyX::Word(WX::W64),
                        found: s_ty,
                    });
                }
                let case_entries = cases.as_slice();
                for ci in 0usize..case_entries.len() {
                    let e = &case_entries[ci].1;
                    for oi in 0usize..e.args.len() {
                        let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &e.args[oi])?;
                    }
                }
                for oi in 0usize..def_edge.args.len() {
                    let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &def_edge.args[oi])?;
                }
            }
            Term::TailCall(_, args) | Term::Return(args) => {
                for oi in 0usize..args.len() {
                    let _ = resolve_mir_opnd_ty(&f.spec, blk, res_tys.as_slice(), &args[oi])?;
                }
            }
            Term::Trap(_) => {}
        }
    }
    Result::Ok(())
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `MirRegTyX::Ptr` is classified as a pointer and never as a scalar integer word.
#[simp]
pub law mir_ptr_distinct_from_word()
    ensures MirRegTyX::Ptr.is_pointer() && !MirRegTyX::Ptr.is_word()
        && !MirRegTyX::Word(WX::W64).is_pointer() && MirRegTyX::Word(WX::W64).is_word()
    by crush([MirRegTyX::is_pointer, MirRegTyX::is_word]);

/// `MirFunSpecX::empty` starts with an empty register-type side table and zero stack bytes.
#[simp]
pub law mir_fun_spec_empty_zero(arity: u32, ret_arity: u32)
    ensures MirFunSpecX::empty(arity, ret_arity).reg_tys.len() == 0usize
        && MirFunSpecX::empty(arity, ret_arity).stack_bytes == 0u64
    by crush([MirFunSpecX::empty::ensures(arity, ret_arity)]);
