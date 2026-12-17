//! AArch64 (A64) compiler dialects `A64SelD` (`a64.sel`) and `A64PhysD` (`a64.phys`)
//! (`machine/a64/dialect.tl`).
//!
//! Implements both ghost `pcb::Dialect` / `DialectBoundary` / `Composes` semantics (bound 1-to-1
//! to `machine/lean/MirA64.lean` under `Machine.*`) and mixed-mode executable `ir::Dialect`
//! mirrors (`A64CondX`, `A64SelOpX`, `A64PhysOpX`, `A64FunSpecX`) with `#[derive(Quote)]` +
//! `#[quote_of(..)]`:
//! - `A64SelD<Wo, X>`: instruction-selected A64 operations over virtual registers (`a64.sel`),
//!   retaining MIR values (`MirVal`), flat memory/trace state (`MirSt`), and LIR register-class
//!   side tables (`MirRegTy`, `MirFunSpec`).
//! - `A64PhysD<Wo, X>`: physical A64 dialect (`a64.phys`) over architectural registers, stack
//!   slots, flags, and explicit stack/guard geometry `[guard_base, guard_base + guard_len)`
//!   (`guard_len >= 4096`), where ANY data load, store, or probe touch overlapping the guard
//!   returns `Step::Exhausted` regardless of base register.

use crate::mir::dialect::{
    MirD, MirFunSpec, MirFunSpecX, MirOp, MirOpX, MirRegTy, MirRegTyX, MirSt, MirVal, MirValX,
};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{
    DefaultOracle, Dialect as ExecDialect, Sg as ExecSg, Val as ExecVal, W as ExecW,
};
use ir::fun::Clause as ExecClause;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i64, u32, u64};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use lang::trap::TrapKind;
use pcb::blk::syntax::{Block, ExternId, Fun, Prog, Term};
use pcb::check::{Composes, DialectBoundary, MachIface};
use pcb::corelang::dialect::{CoreD, core_fn_target, core_key, core_test};
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::trace::{CoreTrace, Oracle, TraceEvent};
use pcb::corelang::val::{Sg, Val, Vals, W};
use pcb::dialect::{Dialect as GhostDialect, DialectReq, FunId, Step};
use pcb::layout::isa::Conv;
use pcb::refine::Rel;
use pcb::sim::rule::SymOp;
use pcb::spec::{Clause, eval_pre_clauses};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;
use std::hash::Hash;

// ---- A64 Architectural Register Constants & AAPCS64 Convention (`MirA64.lean`) ----------------------

/// A64 general-purpose argument / return / abort-code register `x0` (`Machine.A64_X0`).
#[kernel("Machine.A64_X0")]
pub ghost const A64_X0: Nat = 0;

/// A64 secondary argument / return register `x1` (`Machine.A64_X1`).
#[kernel("Machine.A64_X1")]
pub ghost const A64_X1: Nat = 1;

/// A64 indirect-result / Linux syscall-number register `x8` (`Machine.A64_X8`).
#[kernel("Machine.A64_X8")]
pub ghost const A64_X8: Nat = 8;

/// A64 stack-probe loop counter scratch register `x9` (`Machine.A64_X9`).
#[kernel("Machine.A64_X9")]
pub ghost const A64_X9: Nat = 9;

/// A64 Darwin platform-reserved register `x18` (`Machine.A64_X18`).
#[kernel("Machine.A64_X18")]
pub ghost const A64_X18: Nat = 18;

/// A64 first AAPCS64 callee-saved register `x19` (`Machine.A64_X19`).
#[kernel("Machine.A64_X19")]
pub ghost const A64_X19: Nat = 19;

/// A64 frame pointer register `x29` (`Machine.A64_FP`).
#[kernel("Machine.A64_FP")]
pub ghost const A64_FP: Nat = 29;

/// A64 link register `x30` (`Machine.A64_LR`).
#[kernel("Machine.A64_LR")]
pub ghost const A64_LR: Nat = 30;

/// A64 architectural stack pointer `sp` (`Machine.A64_SP`).
#[kernel("Machine.A64_SP")]
pub ghost const A64_SP: Nat = 31;

/// A64 architectural program counter `pc` (`Machine.A64_PC`).
#[kernel("Machine.A64_PC")]
pub ghost const A64_PC: Nat = 32;

/// A64 PSTATE Negative flag `N` (`Machine.A64_N`).
#[kernel("Machine.A64_N")]
pub ghost const A64_N: Nat = 33;

/// A64 PSTATE Zero flag `Z` (`Machine.A64_Z`).
#[kernel("Machine.A64_Z")]
pub ghost const A64_Z: Nat = 34;

/// A64 PSTATE Carry flag `C` (`Machine.A64_C`).
#[kernel("Machine.A64_C")]
pub ghost const A64_C: Nat = 35;

/// A64 PSTATE Overflow flag `V` (`Machine.A64_V`).
#[kernel("Machine.A64_V")]
pub ghost const A64_V: Nat = 36;

/// Executable A64 GPR/special-register index constants matching `Machine.A64_*`.
pub const REG_X0: u32 = 0u32;
/// Executable register index for `x1`.
pub const REG_X1: u32 = 1u32;
/// Executable register index for `x8` (indirect result / Linux sysno).
pub const REG_X8: u32 = 8u32;
/// Executable register index for `x9` (stack-probe counter scratch).
pub const REG_X9: u32 = 9u32;
/// Executable register index for `x18` (Darwin platform-reserved).
pub const REG_X18: u32 = 18u32;
/// Executable register index for `x19` (first callee-saved register).
pub const REG_X19: u32 = 19u32;
/// Executable register index for `x29` (frame pointer `fp`).
pub const REG_FP: u32 = 29u32;
/// Executable register index for `x30` (link register `lr`).
pub const REG_LR: u32 = 30u32;
/// Executable register index for `sp` / `xzr` (`31`).
pub const REG_SP: u32 = 31u32;

/// AAPCS64 calling, stack, and Linux `svc #0` convention (`Machine.a64Conv`).
#[kernel("Machine.a64Conv")]
pub ghost fn a64_conv() -> Conv;

/// Packed `Nat` bitset of AAPCS64 callee-saved registers `x19..x30` (`Machine.a64CalleeSavedMask`).
#[kernel("Machine.a64CalleeSavedMask")]
pub ghost fn a64_callee_saved_mask() -> Nat;

/// A64 4-bit branch condition codes (`0..14`, `Machine.A64Cond`).
#[kernel("Machine.A64Cond")]
pub ghost enum A64Cond {
    /// Equal (`Z == 1`, code `0`).
    Eq,
    /// Not equal (`Z == 0`, code `1`).
    Ne,
    /// Carry set / unsigned higher-or-same (`C == 1`, code `2`).
    Cs,
    /// Carry clear / unsigned lower (`C == 0`, code `3`).
    Cc,
    /// Minus / negative (`N == 1`, code `4`).
    Mi,
    /// Plus / non-negative (`N == 0`, code `5`).
    Pl,
    /// Signed overflow set (`V == 1`, code `6`).
    Vs,
    /// Signed overflow clear (`V == 0`, code `7`).
    Vc,
    /// Unsigned higher (`C == 1 && Z == 0`, code `8`).
    Hi,
    /// Unsigned lower-or-same (`!(C == 1 && Z == 0)`, code `9`).
    Ls,
    /// Signed greater-or-equal (`N == V`, code `10`).
    Ge,
    /// Signed less-than (`N != V`, code `11`).
    Lt,
    /// Signed greater-than (`Z == 0 && N == V`, code `12`).
    Gt,
    /// Signed less-or-equal (`!(Z == 0 && N == V)`, code `13`).
    Le,
    /// Always (`true`, code `14`).
    Al,
}

impl A64Cond {
    /// 4-bit architectural encoding of `self` (`Machine.A64Cond.code`).
    #[kernel("Machine.A64Cond.code")]
    pub fn code(self) -> (c: Nat)
        ensures c <= 14;
}

/// Executable mirror of `A64Cond` quoting to `Machine.A64Cond`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(crate::a64::dialect::A64Cond)]
pub enum A64CondX {
    /// Equal (`0`).
    Eq,
    /// Not equal (`1`).
    Ne,
    /// Carry set / unsigned higher-or-same (`2`).
    Cs,
    /// Carry clear / unsigned lower (`3`).
    Cc,
    /// Minus / negative (`4`).
    Mi,
    /// Plus / non-negative (`5`).
    Pl,
    /// Signed overflow set (`6`).
    Vs,
    /// Signed overflow clear (`7`).
    Vc,
    /// Unsigned higher (`8`).
    Hi,
    /// Unsigned lower-or-same (`9`).
    Ls,
    /// Signed greater-or-equal (`10`).
    Ge,
    /// Signed less-than (`11`).
    Lt,
    /// Signed greater-than (`12`).
    Gt,
    /// Signed less-or-equal (`13`).
    Le,
    /// Always (`14`).
    Al,
}

impl A64CondX {
    /// Returns the 4-bit A64 architectural condition code (`0..=14`).
    pub open(pub) fn code(self) -> (c: u32)
        ensures c <= 14u32
    {
        match self {
            A64CondX::Eq => 0u32,
            A64CondX::Ne => 1u32,
            A64CondX::Cs => 2u32,
            A64CondX::Cc => 3u32,
            A64CondX::Mi => 4u32,
            A64CondX::Pl => 5u32,
            A64CondX::Vs => 6u32,
            A64CondX::Vc => 7u32,
            A64CondX::Hi => 8u32,
            A64CondX::Ls => 9u32,
            A64CondX::Ge => 10u32,
            A64CondX::Lt => 11u32,
            A64CondX::Gt => 12u32,
            A64CondX::Le => 13u32,
            A64CondX::Al => 14u32,
        }
    }

    /// Returns the logical inverse condition code (inverting bit 0 for `0..=13`, keeping `Al`).
    pub open(pub) fn invert(self) -> (inv: A64CondX)
        ensures (self != A64CondX::Al) ==> (inv.code() == (self.code() ^ 1u32))
    {
        match self {
            A64CondX::Eq => A64CondX::Ne,
            A64CondX::Ne => A64CondX::Eq,
            A64CondX::Cs => A64CondX::Cc,
            A64CondX::Cc => A64CondX::Cs,
            A64CondX::Mi => A64CondX::Pl,
            A64CondX::Pl => A64CondX::Mi,
            A64CondX::Vs => A64CondX::Vc,
            A64CondX::Vc => A64CondX::Vs,
            A64CondX::Hi => A64CondX::Ls,
            A64CondX::Ls => A64CondX::Hi,
            A64CondX::Ge => A64CondX::Lt,
            A64CondX::Lt => A64CondX::Ge,
            A64CondX::Gt => A64CondX::Le,
            A64CondX::Le => A64CondX::Gt,
            A64CondX::Al => A64CondX::Al,
        }
    }
}

// ---- `a64.sel` Dialect (`A64SelOp`, `A64SelD`, `MirA64.lean`) ---------------------------------------

/// Instruction-selected A64 operations before physical register allocation
/// (`Machine.A64SelOp`).
#[kernel("Machine.A64SelOp")]
pub ghost enum A64SelOp {
    /// Lowered scalar, memory, or aggregate MIR operation.
    Mir(MirOp),
    /// Checked `adds` + `b.cs` (unsigned) / `b.vs` (signed) -> out-of-line `brk`.
    AddsTrap(Sg, W),
    /// Checked `subs` + `b.cc` (unsigned) / `b.vs` (signed) -> out-of-line `brk`.
    SubsTrap(Sg, W),
    /// Fused multiply-add `madd rd, rn, rm, ra` (`ra + rn * rm`).
    Madd(W),
    /// Fused multiply-subtract `msub rd, rn, rm, ra` (`ra - rn * rm`).
    Msub(W),
    /// Bitwise clear `bic rd, rn, rm` (`rn & ~rm`).
    Bic(W),
    /// Bitwise OR-NOT `orn rd, rn, rm` (`rn | ~rm`).
    Orn(W),
    /// Bitwise XOR-NOT `eon rd, rn, rm` (`rn ^ ~rm`).
    Eon(W),
    /// Folded immediate-offset address arithmetic `[base, #off]`.
    AddrOff,
    /// Folded scaled-register address arithmetic `[base, idx, lsl #sh]`.
    AddrScale,
    /// Count leading zeros `clz rd, rn` (`k_clz`).
    Clz(W),
    /// Bit reverse `rbit rd, rn` (`k_rbit`).
    Rbit(W),
    /// IEEE 802.3 CRC-32 `crc32{b,h,w,x}` (`k_crc32`).
    Crc32(W),
    /// Castagnoli CRC-32C `crc32c{b,h,w,x}` (`k_crc32c`).
    Crc32c(W),
}

/// Executable mirror of `A64SelOp` quoting 1-to-1 to `Machine.A64SelOp`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(crate::a64::dialect::A64SelOp)]
pub enum A64SelOpX {
    /// Lowered MIR operation.
    Mir(MirOpX),
    /// Checked `adds` + `b.cs`/`b.vs` trap fusion.
    AddsTrap(ExecSg, ExecW),
    /// Checked `subs` + `b.cc`/`b.vs` trap fusion.
    SubsTrap(ExecSg, ExecW),
    /// Fused `madd rd, rn, rm, ra`.
    Madd(ExecW),
    /// Fused `msub rd, rn, rm, ra`.
    Msub(ExecW),
    /// Bitwise `bic rd, rn, rm`.
    Bic(ExecW),
    /// Bitwise `orn rd, rn, rm`.
    Orn(ExecW),
    /// Bitwise `eon rd, rn, rm`.
    Eon(ExecW),
    /// Folded `[base, #off]` addressing mode.
    AddrOff,
    /// Folded `[base, idx, lsl #sh]` addressing mode.
    AddrScale,
    /// `clz rd, rn`.
    Clz(ExecW),
    /// `rbit rd, rn`.
    Rbit(ExecW),
    /// `crc32{b,h,w,x}`.
    Crc32(ExecW),
    /// `crc32c{b,h,w,x}`.
    Crc32c(ExecW),
}

/// Symbolic reading of `A64SelOp` into `pcb::sim::rule::SymOp` (`Machine.a64SelOpToSymOp`).
#[kernel("Machine.a64SelOpToSymOp")]
pub ghost fn a64_sel_op_to_sym_op(op: A64SelOp) -> SymOp;

/// Operational step of one `a64.sel` instruction over `MirVal` and `MirSt` (`Machine.a64SelStepOp`).
#[kernel("Machine.a64SelStepOp")]
pub ghost fn a64_sel_step_op<X: Exts>(
    op: A64SelOp,
    args: Seq<MirVal>,
    st: MirSt,
) -> Step<MirVal, MirSt>;

/// The `a64.sel` instruction-selected A64 dialect over virtual registers
/// (`Machine.A64SelD`).
#[kernel("Machine.A64SelD")]
pub ghost struct A64SelD<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> GhostDialect for A64SelD<Wo, X> {
    type Val = MirVal;
    type St = MirSt;
    type Op = A64SelOp;
    type Ty = MirRegTy;
    type Spec = MirFunSpec;

    open(pub) fn op(o: A64SelOp, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        a64_sel_step_op::<X>(o, args, s)
    }

    open(pub) fn test(v: MirVal) -> Option<bool> {
        MirD::<Wo, X>::test(v)
    }

    open(pub) fn key(v: MirVal) -> Option<Nat> {
        MirD::<Wo, X>::key(v)
    }

    open(pub) fn fn_target(v: MirVal) -> Option<FunId> {
        MirD::<Wo, X>::fn_target(v)
    }

    open(pub) fn ext_call(eid: ExternId, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        MirD::<Wo, X>::ext_call(eid, args, s)
    }
}

impl<Wo: Oracle, X: Exts> DialectReq for A64SelD<Wo, X> {
    open(pub) fn req(spec: MirFunSpec, args: Seq<MirVal>, s: MirSt) -> Prop {
        MirD::<Wo, X>::req(spec, args, s)
    }
}

impl<Wo: Oracle, X: Exts> DialectBoundary for A64SelD<Wo, X> {
    open(pub) fn entry_repr(
        i: &MachIface,
        f: FunId,
        args: Seq<MirVal>,
        st: MirSt,
        abs_args: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        MirD::<Wo, X>::entry_repr(i, f, args, st, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &MachIface,
        f: FunId,
        init_args: Seq<MirVal>,
        init_st: MirSt,
        ret_vals: Seq<MirVal>,
        ret_st: MirSt,
        abs_ret: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        MirD::<Wo, X>::ret_repr(i, f, init_args, init_st, ret_vals, ret_st, abs_ret, abs_tr)
    }

    open(pub) fn may_exhaust() -> bool {
        false
    }

    open(pub) fn spec_matches_iface(fd: &Fun<A64SelD<Wo, X>>, i: &MachIface) -> Prop {
        fd.arity == i.arity && fd.spec.pre_clauses == i.pre_clauses
    }

    #[kernel("Machine.a64SelDialectBoundary")]
    law entry_implies_req(
        fd: &Fun<A64SelD<Wo, X>>,
        i: &MachIface,
        f: FunId,
        args: Seq<MirVal>,
        s: MirSt,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    );
}

impl<Wo: Oracle, X: Exts> Composes for A64SelD<Wo, X> {
    #[kernel("Machine.a64SelComposes")]
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface);
}

impl<Wo: Oracle, X: Exts> ExecDialect for A64SelD<Wo, X> {
    type ValX = MirValX;
    type OpX = A64SelOpX;
    type TyX = MirRegTyX;
    type SpecX = MirFunSpecX;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "a64.sel"
    {
        "a64.sel"
    }
}

// ---- `a64.phys` Dialect (`A64PhysSt`, `A64PhysOp`, `A64FunSpec`, `A64PhysD`, `MirA64.lean`) ---------

/// Default canonical stack-guard base virtual address (`0x7_0FFF_C000`, `Machine.A64_DEFAULT_GUARD_BASE`).
#[kernel("Machine.A64_DEFAULT_GUARD_BASE")]
pub ghost const A64_DEFAULT_GUARD_BASE: Nat = 0x70FFFC000;

/// Default canonical stack-guard byte length (`16384 >= 4096`, `Machine.A64_DEFAULT_GUARD_LEN`).
#[kernel("Machine.A64_DEFAULT_GUARD_LEN")]
pub ghost const A64_DEFAULT_GUARD_LEN: Nat = 16384;

/// Default canonical mapped stack base virtual address (`0x7_1000_0000`, `Machine.A64_DEFAULT_STACK_BASE`).
#[kernel("Machine.A64_DEFAULT_STACK_BASE")]
pub ghost const A64_DEFAULT_STACK_BASE: Nat = 0x710000000;

/// Default canonical mapped stack byte length (`8 MiB`, `Machine.A64_DEFAULT_STACK_LEN`).
#[kernel("Machine.A64_DEFAULT_STACK_LEN")]
pub ghost const A64_DEFAULT_STACK_LEN: Nat = 0x800000;

/// Physical A64 machine state recording world trace, mapped stack `[stack_base, stack_base + stack_len)`,
/// and unmapped stack guard `[guard_base, guard_base + guard_len)` (`Machine.A64PhysSt`).
#[kernel("Machine.A64PhysSt")]
pub ghost struct A64PhysSt {
    /// Chronological world interaction trace matching Core's `CoreTrace`.
    pub trace: CoreTrace,
    /// Lowest usable virtual address of the mapped stack.
    pub stack_base: Nat,
    /// Byte length of the mapped stack.
    pub stack_len: Nat,
    /// Lowest virtual address of the unmapped stack guard region.
    pub guard_base: Nat,
    /// Byte length of the unmapped stack guard region (`>= 4096`).
    pub guard_len: Nat,
}

impl A64PhysSt {
    /// Canonical boundary physical state with default stack/guard geometry and trace `tr`
    /// (`Machine.A64PhysSt.ofTrace`).
    #[kernel("Machine.A64PhysSt.ofTrace")]
    pub fn of_trace(tr: CoreTrace) -> (st: A64PhysSt)
        ensures st.trace == tr
            && st.stack_base == A64_DEFAULT_STACK_BASE
            && st.stack_len == A64_DEFAULT_STACK_LEN
            && st.guard_base == A64_DEFAULT_GUARD_BASE
            && st.guard_len == A64_DEFAULT_GUARD_LEN;
}

/// guard-page overlap predicate (`Machine.inStackGuard`):
/// returns `true` iff any byte of `[addr, addr + sz)` overlaps `[st.guard_base, st.guard_base + st.guard_len)`,
/// independent of which base register (`sp`, `x29`, or any GPR) formed `addr`.
#[kernel("Machine.inStackGuard")]
pub ghost fn in_stack_guard(st: A64PhysSt, addr: Nat, sz: Nat) -> (hit: bool)
    ensures hit <==> (0 < sz && 0 < st.guard_len && addr < st.guard_base + st.guard_len && st.guard_base < addr + sz);

/// Effective unsigned address `base + off` clamped at `0` on negative underflow (`Machine.physEffAddr`).
#[kernel("Machine.physEffAddr")]
pub ghost fn phys_eff_addr(base: Nat, off: Int) -> Nat;

/// Physical A64 operations (`Machine.A64PhysOp`).
///
/// Every data memory access (`LdrPhys`, `StrPhys`, `ProbeTouch`) checks `in_stack_guard` first
/// regardless of `base_reg` and yields `Step::Exhausted` on any guard overlap.
#[kernel("Machine.A64PhysOp")]
pub ghost enum A64PhysOp {
    /// Selected A64 scalar/ALU/memory operation.
    Sel(A64SelOp),
    /// Physical register/stack load `(width, base_reg, byte_off)` checking `in_stack_guard`.
    LdrPhys(W, Nat, Int),
    /// Physical register/stack store `(width, base_reg, byte_off)` checking `in_stack_guard`.
    StrPhys(W, Nat, Int),
    /// In-block conditional trap (`b.cond` -> out-of-line `brk #imm16`) with optional `Abort` `x0` tag.
    TrapIf(TrapKind, Option<Nat>),
    /// Stack-probe touch `str xzr, [sp]` of `sz` bytes checking `in_stack_guard`.
    ProbeTouch(Nat),
}

/// Executable mirror of `A64PhysOp` quoting 1-to-1 to `Machine.A64PhysOp`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(crate::a64::dialect::A64PhysOp)]
pub enum A64PhysOpX {
    /// Selected A64 operation.
    Sel(A64SelOpX),
    /// Physical load `(width, base_reg, byte_off)`.
    LdrPhys(ExecW, u32, i64),
    /// Physical store `(width, base_reg, byte_off)`.
    StrPhys(ExecW, u32, i64),
    /// In-block conditional trap `(kind, abort_x0)`.
    TrapIf(TrapKind, Option<u64>),
    /// Stack-probe touch of `sz` bytes (`str xzr, [sp]`).
    ProbeTouch(u32),
}

/// Physical A64 function specification carrying `MachIface` preconditions, return arity,
/// certified frame byte size, and stack-probe flag (`Machine.A64FunSpec`).
#[kernel("Machine.A64FunSpec")]
pub ghost struct A64FunSpec {
    /// Entry parameter arity.
    pub arity: Nat,
    /// Return value arity.
    pub ret_arity: Nat,
    /// Entry `requires` clauses matching `MachIface.pre_clauses`.
    pub pre_clauses: Seq<Clause>,
    /// Certified local stack frame size in bytes (16-byte aligned).
    pub frame_bytes: Nat,
    /// Whether this function emits the certified 4 KB stack-probe prologue (mandatory for `frame_bytes > 4096`).
    pub has_probe: bool,
}

/// Executable mirror of `A64FunSpec` quoting 1-to-1 to `Machine.A64FunSpec`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(crate::a64::dialect::A64FunSpec)]
pub struct A64FunSpecX {
    /// Entry parameter arity.
    pub arity: u32,
    /// Return value arity.
    pub ret_arity: u32,
    /// Entry `requires` clauses mirroring `A64FunSpec.pre_clauses`.
    pub pre_clauses: Vec<ExecClause>,
    /// Certified local stack frame size in bytes (16-byte aligned).
    pub frame_bytes: u32,
    /// Whether this function carries a 4 KB stack-probe prologue.
    pub has_probe: bool,
}

impl Drop for A64FunSpecX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let A64FunSpecX {
            arity: _,
            ret_arity: _,
            pre_clauses,
            frame_bytes: _,
            has_probe: _,
        } = self;
        let _ = pre_clauses;
    }
}

impl A64FunSpecX {
    /// Constructs a new `A64FunSpecX` for a function with the given arity, return arity,
    /// preconditions, frame size, and probe flag.
    pub fn new(
        arity: u32,
        ret_arity: u32,
        pre_clauses: Vec<ExecClause>,
        frame_bytes: u32,
        has_probe: bool,
    ) -> (spec: A64FunSpecX)
        ensures spec.arity == arity
            && spec.ret_arity == ret_arity
            && spec.frame_bytes == frame_bytes
            && spec.has_probe == has_probe
    {
        A64FunSpecX {
            arity,
            ret_arity,
            pre_clauses,
            frame_bytes,
            has_probe,
        }
    }
}

/// Operational step of one `a64.phys` instruction over canonical `Val` and `A64PhysSt`
/// (`Machine.a64PhysStepOp`).
#[kernel("Machine.a64PhysStepOp")]
pub ghost fn a64_phys_step_op<X: Exts>(
    op: A64PhysOp,
    args: Seq<Val>,
    st: A64PhysSt,
) -> Step<Val, A64PhysSt>;

/// The `a64.phys` physical A64 dialect over registers, stack slots, and flags
/// (`Machine.A64PhysD`).
#[kernel("Machine.A64PhysD")]
pub ghost struct A64PhysD<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> GhostDialect for A64PhysD<Wo, X> {
    type Val = Val;
    type St = A64PhysSt;
    type Op = A64PhysOp;
    type Ty = MirRegTy;
    type Spec = A64FunSpec;

    open(pub) fn op(o: A64PhysOp, args: Seq<Val>, s: A64PhysSt) -> Step<Val, A64PhysSt> {
        a64_phys_step_op::<X>(o, args, s)
    }

    open(pub) fn test(v: Val) -> Option<bool> {
        core_test(v)
    }

    open(pub) fn key(v: Val) -> Option<Nat> {
        core_key(v)
    }

    open(pub) fn fn_target(v: Val) -> Option<FunId> {
        core_fn_target(v)
    }

    open(pub) fn ext_call(eid: ExternId, args: Seq<Val>, s: A64PhysSt) -> Step<Val, A64PhysSt> {
        let ans = Wo::answer(s.trace, eid, args);
        let ev = TraceEvent {
            ext: eid,
            args: Vals::of_seq(args),
            answer: Vals::of_seq(ans),
        };
        Step::Next(
            ans,
            A64PhysSt {
                trace: s.trace.push(ev),
                stack_base: s.stack_base,
                stack_len: s.stack_len,
                guard_base: s.guard_base,
                guard_len: s.guard_len,
            },
        )
    }
}

/// Decidable check that a `Term<A64PhysD>` matches return arity `ret_arity` (`Machine.a64TermRetArityOk`).
#[kernel("Machine.a64TermRetArityOk")]
pub ghost fn a64_term_ret_arity_ok<Wo: Oracle, X: Exts>(
    ret_arity: Nat,
    term: Term<A64PhysD<Wo, X>>,
) -> bool;

/// Decidable check that a `Block<A64PhysD>` terminator matches `ret_arity` (`Machine.a64BlockRetArityOk`).
#[kernel("Machine.a64BlockRetArityOk")]
pub ghost fn a64_block_ret_arity_ok<Wo: Oracle, X: Exts>(
    ret_arity: Nat,
    blk: Block<A64PhysD<Wo, X>>,
) -> bool;

/// Decidable check that every block in `fp: &Fun<A64PhysD>` matches `ret_arity` (`Machine.a64FunRetArityOk`).
#[kernel("Machine.a64FunRetArityOk")]
pub ghost fn a64_fun_ret_arity_ok<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    ret_arity: Nat,
) -> bool;

impl<Wo: Oracle, X: Exts> DialectReq for A64PhysD<Wo, X> {
    open(pub) fn req(spec: A64FunSpec, args: Seq<Val>, s: A64PhysSt) -> Prop {
        s == A64PhysSt::of_trace(s.trace) && eval_pre_clauses(spec.pre_clauses, args, s.trace)
    }
}

impl<Wo: Oracle, X: Exts> DialectBoundary for A64PhysD<Wo, X> {
    open(pub) fn entry_repr(
        i: &MachIface,
        _f: FunId,
        args: Seq<Val>,
        st: A64PhysSt,
        abs_args: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        args == abs_args
            && st == A64PhysSt::of_trace(abs_tr)
            && args.len() == i.arity
            && eval_pre_clauses(i.pre_clauses, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &MachIface,
        _f: FunId,
        _init_args: Seq<Val>,
        st0: A64PhysSt,
        ret_vals: Seq<Val>,
        st1: A64PhysSt,
        abs_ret: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        ret_vals == abs_ret
            && st1
                == A64PhysSt {
                    trace: abs_tr,
                    stack_base: st0.stack_base,
                    stack_len: st0.stack_len,
                    guard_base: st0.guard_base,
                    guard_len: st0.guard_len,
                }
            && ret_vals.len() == i.ret_arity
    }

    open(pub) fn may_exhaust() -> bool {
        false
    }

    open(pub) fn spec_matches_iface(fd: &Fun<A64PhysD<Wo, X>>, i: &MachIface) -> Prop {
        fd.arity == i.arity
            && fd.spec.ret_arity == i.ret_arity
            && fd.spec.pre_clauses == i.pre_clauses
            && a64_fun_ret_arity_ok(fd, i.ret_arity) == true
    }

    #[kernel("Machine.a64PhysDialectBoundary")]
    law entry_implies_req(
        fd: &Fun<A64PhysD<Wo, X>>,
        i: &MachIface,
        f: FunId,
        args: Seq<Val>,
        s: A64PhysSt,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    );
}

impl<Wo: Oracle, X: Exts> Composes for A64PhysD<Wo, X> {
    #[kernel("Machine.a64PhysComposes")]
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface);
}

impl<Wo: Oracle, X: Exts> ExecDialect for A64PhysD<Wo, X> {
    type ValX = ExecVal;
    type OpX = A64PhysOpX;
    type TyX = MirRegTyX;
    type SpecX = A64FunSpecX;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "a64.phys"
    {
        "a64.phys"
    }
}

/// guard-exhaustion refinement relation (`allow_exhaust == true`) between `MirD` and `A64PhysD`
/// (`Machine.a64PhysExhaustRel`).
#[kernel("Machine.a64PhysExhaustRel")]
pub ghost fn a64_phys_exhaust_rel<Wo: Oracle, X: Exts>(
    p_mir: &Prog<MirD<Wo, X>>,
) -> Rel<MirD<Wo, X>, A64PhysD<Wo, X>>;
