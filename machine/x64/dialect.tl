//! x86-64 compiler dialects `X64SelD` (`x64.sel`) and `X64PhysD` (`x64.phys`)
//! (`machine/x64/dialect.tl`).
//!
//! Implements both ghost `pcb::Dialect` / `DialectBoundary` / `Composes` semantics and mixed-mode
//! executable `ir::Dialect` mirrors (`X64CondX`, `X64SelOpX`, `X64PhysOpX`, `X64FunSpecX`) with
//! `#[derive(Quote)]` + `#[quote_of(..)]`:
//! - `X64SelD<Wo, X>`: instruction-selected x86-64 operations over virtual registers (`x64.sel`),
//!   retaining MIR values (`MirVal`), flat memory/trace state (`MirSt`), and LIR register-class
//!   side tables (`MirRegTy`, `MirFunSpec`), capturing two-address ALU ops, guarded `cqo`/`idiv`,
//!   `rcx`-constrained shifts, `lea`, `lzcnt`/`tzcnt`/`popcnt`/`bswap`/`crc32`, and `jo`/`jb`
//!   checked arithmetic traps;
//! - `X64PhysD<Wo, X>`: physical x86-64 dialect (`x64.phys`) over architectural registers
//!   `rax..r15`, `rsp`, RFLAGS (`CF`, `ZF`, `SF`, `OF`, `PF`), stack slots, and explicit
//!   stack/guard geometry `[guard_base, guard_base + guard_len)` (`guard_len >= 4096`), where ANY
//!   data load, store, or `or qword [rsp], 0` probe touch overlapping the guard returns
//!   `Step::Exhausted` regardless of base register.

use crate::mir::dialect::{
    MirD, MirFunSpec, MirFunSpecX, MirOp, MirOpX, MirRegTy, MirRegTyX, MirSt, MirVal, MirValX,
    embed_core_val, mir_op_to_core_op, mir_op_to_sym_op, project_mir_val,
};
use crate::x64::rules::{
    KEY_X64_BSWAP32, KEY_X64_BSWAP64, KEY_X64_CRC32C_B, KEY_X64_CRC32C_H, KEY_X64_CRC32C_Q,
    KEY_X64_CRC32C_W, KEY_X64_LEA_ADDR, KEY_X64_LZCNT32, KEY_X64_LZCNT64, KEY_X64_POPCNT32,
    KEY_X64_POPCNT64, KEY_X64_TZCNT32, KEY_X64_TZCNT64, eval_x64_add_trap, eval_x64_cqo_idiv,
    eval_x64_imul_trap, eval_x64_sub_trap, k_bswap_nat, k_crc32c_nat, k_lzcnt_nat, k_popcnt_nat,
    k_tzcnt_nat,
};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{
    Bin as ExecBin, DefaultOracle, Dialect as ExecDialect, Sg as ExecSg, Val as ExecVal,
    W as ExecW,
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
use pcb::blk::sem::Out;
use pcb::blk::syntax::{Block, ExternId, Fun, Prog, Term};
use pcb::check::{Composes, DialectBoundary, MachIface, composes_of_realizable_det};
use pcb::corelang::dialect::{
    core_fn_target, core_key, core_step_op, core_test, eval_wrap_bin,
};
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::ops::Tagged;
use pcb::corelang::tags::{PrimKey, SurfTag};
use pcb::corelang::trace::{CoreTrace, Oracle, TraceEvent};
use pcb::corelang::val::{Bin, Sg, Val, Vals, W};
use pcb::dialect::{Dialect as GhostDialect, DialectReq, FunId, Step};
use pcb::layout::isa::Conv;
use pcb::pack::bits_bit;
use pcb::refine::{Rel, list_rel2, prog_req};
use pcb::sim::rule::SymOp;
use pcb::spec::{Clause, eval_pre_clauses};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;
use std::hash::Hash;
use tcb::spec::isa::x64::conv as tcb_x64_conv;

// ---- x86-64 Architectural Register Constants & SysV AMD64 Convention (`tcb/spec/isa/x64/conv.tl`) ---

/// x86-64 accumulator / primary return / Linux syscall-number register `rax` (`0`).
pub ghost const X64_RAX: Nat = tcb_x64_conv::X64_RAX;
/// x86-64 fourth argument / shift-count (`cl`) / `syscall`-clobbered register `rcx` (`1`).
pub ghost const X64_RCX: Nat = tcb_x64_conv::X64_RCX;
/// x86-64 third argument / secondary 16-byte return / high dividend register `rdx` (`2`).
pub ghost const X64_RDX: Nat = tcb_x64_conv::X64_RDX;
/// x86-64 callee-saved GPR `rbx` (`3`).
pub ghost const X64_RBX: Nat = tcb_x64_conv::X64_RBX;
/// x86-64 architectural stack pointer `rsp` (`4`).
pub ghost const X64_RSP: Nat = tcb_x64_conv::X64_RSP;
/// x86-64 callee-saved frame pointer `rbp` (`5`).
pub ghost const X64_RBP: Nat = tcb_x64_conv::X64_RBP;
/// x86-64 second SysV integer argument register `rsi` (`6`).
pub ghost const X64_RSI: Nat = tcb_x64_conv::X64_RSI;
/// x86-64 first SysV integer argument / sret / abort-code register `rdi` (`7`).
pub ghost const X64_RDI: Nat = tcb_x64_conv::X64_RDI;
/// x86-64 fifth SysV integer argument register `r8` (`8`).
pub ghost const X64_R8: Nat = tcb_x64_conv::X64_R8;
/// x86-64 sixth SysV integer argument register `r9` (`9`).
pub ghost const X64_R9: Nat = tcb_x64_conv::X64_R9;
/// x86-64 caller-saved / Linux fourth syscall-argument register `r10` (`10`).
pub ghost const X64_R10: Nat = tcb_x64_conv::X64_R10;
/// x86-64 caller-saved / stack-probe loop counter / `syscall`-clobbered register `r11` (`11`).
pub ghost const X64_R11: Nat = tcb_x64_conv::X64_R11;
/// x86-64 callee-saved GPR `r12` (`12`).
pub ghost const X64_R12: Nat = tcb_x64_conv::X64_R12;
/// x86-64 callee-saved GPR `r13` (`13`).
pub ghost const X64_R13: Nat = tcb_x64_conv::X64_R13;
/// x86-64 callee-saved GPR `r14` (`14`).
pub ghost const X64_R14: Nat = tcb_x64_conv::X64_R14;
/// x86-64 callee-saved GPR `r15` (`15`).
pub ghost const X64_R15: Nat = tcb_x64_conv::X64_R15;
/// x86-64 instruction pointer `rip` (`16`).
pub ghost const X64_RIP: Nat = tcb_x64_conv::X64_RIP;
/// x86-64 RFLAGS Carry flag `CF` (`17`).
pub ghost const X64_CF: Nat = tcb_x64_conv::X64_CF;
/// x86-64 RFLAGS Zero flag `ZF` (`18`).
pub ghost const X64_ZF: Nat = tcb_x64_conv::X64_ZF;
/// x86-64 RFLAGS Sign flag `SF` (`19`).
pub ghost const X64_SF: Nat = tcb_x64_conv::X64_SF;
/// x86-64 RFLAGS Overflow flag `OF` (`20`).
pub ghost const X64_OF: Nat = tcb_x64_conv::X64_OF;
/// x86-64 RFLAGS Parity flag `PF` (`21`).
pub ghost const X64_PF: Nat = tcb_x64_conv::X64_PF;
/// x86-64 Time-Stamp Counter `TSC` (`22`).
pub ghost const X64_TSC: Nat = tcb_x64_conv::X64_TSC;

/// Executable register index for `rax` (`0`).
pub const REG_RAX: u32 = 0u32;
/// Executable register index for `rcx` (`1`, shift count `cl`).
pub const REG_RCX: u32 = 1u32;
/// Executable register index for `rdx` (`2`, 16-byte secondary return / high dividend).
pub const REG_RDX: u32 = 2u32;
/// Executable register index for `rbx` (`3`, callee-saved).
pub const REG_RBX: u32 = 3u32;
/// Executable register index for `rsp` (`4`, stack pointer).
pub const REG_RSP: u32 = 4u32;
/// Executable register index for `rbp` (`5`, frame pointer, callee-saved).
pub const REG_RBP: u32 = 5u32;
/// Executable register index for `rsi` (`6`, second SysV argument).
pub const REG_RSI: u32 = 6u32;
/// Executable register index for `rdi` (`7`, first SysV argument / abort code).
pub const REG_RDI: u32 = 7u32;
/// Executable register index for `r8` (`8`).
pub const REG_R8: u32 = 8u32;
/// Executable register index for `r9` (`9`).
pub const REG_R9: u32 = 9u32;
/// Executable register index for `r10` (`10`).
pub const REG_R10: u32 = 10u32;
/// Executable register index for `r11` (`11`, stack-probe loop counter).
pub const REG_R11: u32 = 11u32;
/// Executable register index for `r12` (`12`, callee-saved).
pub const REG_R12: u32 = 12u32;
/// Executable register index for `r13` (`13`, callee-saved).
pub const REG_R13: u32 = 13u32;
/// Executable register index for `r14` (`14`, callee-saved).
pub const REG_R14: u32 = 14u32;
/// Executable register index for `r15` (`15`, callee-saved).
pub const REG_R15: u32 = 15u32;

/// System V AMD64 calling, stack, and Linux `syscall` convention (`pcb::layout::isa::Conv`).
pub open(pub) ghost fn x64_conv() -> (c: Conv)
    ensures c.sp_reg == X64_RSP
        && c.frame_reg == X64_RBP
        && c.link_reg == Option::None
        && c.stack_align == 16
        && c.red_zone == 128
{
    Conv {
        arg_regs: Seq::from([X64_RDI, X64_RSI, X64_RDX, X64_RCX, X64_R8, X64_R9]),
        ret_regs: Seq::from([X64_RAX, X64_RDX]),
        callee_saved: Seq::from([X64_RBX, X64_RBP, X64_R12, X64_R13, X64_R14, X64_R15]),
        link_reg: Option::None,
        sp_reg: X64_RSP,
        frame_reg: X64_RBP,
        stack_align: 16,
        red_zone: 128,
        syscall_num_reg: X64_RAX,
        syscall_arg_regs: Seq::from([X64_RDI, X64_RSI, X64_RDX, X64_R10, X64_R8, X64_R9]),
        syscall_ret_reg: X64_RAX,
    }
}

/// Packed `Nat` bitset of SysV AMD64 callee-saved registers (`rbx`, `rbp`, `r12..=r15`).
pub open(pub) ghost fn x64_callee_saved_mask() -> (mask: Nat)
    ensures mask
        == bits_bit(X64_RBX)
            + bits_bit(X64_RBP)
            + bits_bit(X64_R12)
            + bits_bit(X64_R13)
            + bits_bit(X64_R14)
            + bits_bit(X64_R15)
{
    bits_bit(X64_RBX)
        + bits_bit(X64_RBP)
        + bits_bit(X64_R12)
        + bits_bit(X64_R13)
        + bits_bit(X64_R14)
        + bits_bit(X64_R15)
}

/// x86-64 4-bit condition codes (`0..=15`) used by `jcc`, `setcc`, and `cmovcc`.
pub ghost enum X64Cond {
    /// Overflow (`OF == 1`, code `0`, `jo`).
    O,
    /// No overflow (`OF == 0`, code `1`, `jno`).
    No,
    /// Below / carry (`CF == 1`, code `2`, `jb`/`jc`).
    B,
    /// Above or equal / no carry (`CF == 0`, code `3`, `jae`/`jnc`).
    Ae,
    /// Equal / zero (`ZF == 1`, code `4`, `je`/`jz`).
    E,
    /// Not equal / non-zero (`ZF == 0`, code `5`, `jne`/`jnz`).
    Ne,
    /// Below or equal (`CF == 1 || ZF == 1`, code `6`, `jbe`).
    Be,
    /// Above (`CF == 0 && ZF == 0`, code `7`, `ja`).
    A,
    /// Sign / negative (`SF == 1`, code `8`, `js`).
    S,
    /// Not sign / non-negative (`SF == 0`, code `9`, `jns`).
    Ns,
    /// Parity even (`PF == 1`, code `10`, `jp`).
    P,
    /// Parity odd (`PF == 0`, code `11`, `jnp`).
    Np,
    /// Signed less-than (`SF != OF`, code `12`, `jl`).
    L,
    /// Signed greater-or-equal (`SF == OF`, code `13`, `jge`).
    Ge,
    /// Signed less-or-equal (`ZF == 1 || SF != OF`, code `14`, `jle`).
    Le,
    /// Signed greater-than (`ZF == 0 && SF == OF`, code `15`, `jg`).
    G,
}

impl X64Cond {
    /// 4-bit architectural encoding of `self` (`0..=15`).
    pub open(pub) fn code(self) -> (c: Nat)
        ensures c <= 15
    {
        match self {
            X64Cond::O => 0,
            X64Cond::No => 1,
            X64Cond::B => 2,
            X64Cond::Ae => 3,
            X64Cond::E => 4,
            X64Cond::Ne => 5,
            X64Cond::Be => 6,
            X64Cond::A => 7,
            X64Cond::S => 8,
            X64Cond::Ns => 9,
            X64Cond::P => 10,
            X64Cond::Np => 11,
            X64Cond::L => 12,
            X64Cond::Ge => 13,
            X64Cond::Le => 14,
            X64Cond::G => 15,
        }
    }
}

/// Executable mirror of `X64Cond` quoting to `crate::x64::dialect::X64Cond`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(crate::x64::dialect::X64Cond)]
pub enum X64CondX {
    /// Overflow (`0`, `jo`).
    O,
    /// No overflow (`1`, `jno`).
    No,
    /// Below / carry (`2`, `jb`).
    B,
    /// Above or equal (`3`, `jae`).
    Ae,
    /// Equal / zero (`4`, `je`).
    E,
    /// Not equal / non-zero (`5`, `jne`).
    Ne,
    /// Below or equal (`6`, `jbe`).
    Be,
    /// Above (`7`, `ja`).
    A,
    /// Sign (`8`, `js`).
    S,
    /// Not sign (`9`, `jns`).
    Ns,
    /// Parity even (`10`, `jp`).
    P,
    /// Parity odd (`11`, `jnp`).
    Np,
    /// Signed less-than (`12`, `jl`).
    L,
    /// Signed greater-or-equal (`13`, `jge`).
    Ge,
    /// Signed less-or-equal (`14`, `jle`).
    Le,
    /// Signed greater-than (`15`, `jg`).
    G,
}

impl X64CondX {
    /// Returns the 4-bit x86-64 architectural condition code (`0..=15`).
    pub open(pub) fn code(self) -> (c: u32)
        ensures c <= 15u32
    {
        match self {
            X64CondX::O => 0u32,
            X64CondX::No => 1u32,
            X64CondX::B => 2u32,
            X64CondX::Ae => 3u32,
            X64CondX::E => 4u32,
            X64CondX::Ne => 5u32,
            X64CondX::Be => 6u32,
            X64CondX::A => 7u32,
            X64CondX::S => 8u32,
            X64CondX::Ns => 9u32,
            X64CondX::P => 10u32,
            X64CondX::Np => 11u32,
            X64CondX::L => 12u32,
            X64CondX::Ge => 13u32,
            X64CondX::Le => 14u32,
            X64CondX::G => 15u32,
        }
    }

    /// Returns the logical inverse condition code (`code ^ 1`).
    pub open(pub) fn invert(self) -> (inv: X64CondX)
        ensures inv.code() == (self.code() ^ 1u32)
    {
        match self {
            X64CondX::O => X64CondX::No,
            X64CondX::No => X64CondX::O,
            X64CondX::B => X64CondX::Ae,
            X64CondX::Ae => X64CondX::B,
            X64CondX::E => X64CondX::Ne,
            X64CondX::Ne => X64CondX::E,
            X64CondX::Be => X64CondX::A,
            X64CondX::A => X64CondX::Be,
            X64CondX::S => X64CondX::Ns,
            X64CondX::Ns => X64CondX::S,
            X64CondX::P => X64CondX::Np,
            X64CondX::Np => X64CondX::P,
            X64CondX::L => X64CondX::Ge,
            X64CondX::Ge => X64CondX::L,
            X64CondX::Le => X64CondX::G,
            X64CondX::G => X64CondX::Le,
        }
    }
}

// ---- `x64.sel` Dialect (`X64SelOp`, `X64SelD`) ------------------------------------------------------

/// Instruction-selected x86-64 operations before physical register allocation (`x64.sel`).
pub ghost enum X64SelOp {
    /// Lowered scalar, memory, or aggregate MIR operation.
    Mir(MirOp),
    /// Two-address destructive ALU op (`dst = dst op src`: `add`, `sub`, `imul`, `and`, `or`, `xor`).
    TwoAddrAlu(Bin, W),
    /// Checked `add` + `jb` (unsigned `CF == 1`) / `jo` (signed `OF == 1`) -> out-of-line `ud2`.
    AddTrap(Sg, W),
    /// Checked `sub` + `jb` (unsigned `CF == 1`) / `jo` (signed `OF == 1`) -> out-of-line `ud2`.
    SubTrap(Sg, W),
    /// Checked `imul`/`mul` + `jo` (`OF == CF == 1`) -> out-of-line `ud2`.
    ImulTrap(Sg, W),
    /// Guarded `cqo`/`cdq` + `idiv` (signed) or zero-`rdx` + `div` (unsigned); `is_rem` selects `rdx` vs `rax`.
    CqoIdiv(Sg, W, bool),
    /// Variable shift with count constrained to `rcx`/`cl` (`shl`, `shr`, `sar`).
    ShiftCl(Bin, Sg, W),
    /// Folded 3-operand address arithmetic `lea dst, [base + idx * (1 << scale) + disp]`.
    LeaAddr,
    /// Count leading zeros `lzcnt dst, src` (`k_clz`).
    Lzcnt(W),
    /// Count trailing zeros `tzcnt dst, src` (`k_ctz`).
    Tzcnt(W),
    /// Population count `popcnt dst, src` (`k_popcnt`).
    Popcnt(W),
    /// Byte swap `bswap dst` (`k_bswap`).
    Bswap(W),
    /// Castagnoli SSE4.2 `crc32 dst, src` (`k_crc32c`).
    Crc32c(W),
}

/// Executable mirror of `X64SelOp` quoting 1-to-1 to `crate::x64::dialect::X64SelOp`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(crate::x64::dialect::X64SelOp)]
pub enum X64SelOpX {
    /// Lowered MIR operation.
    Mir(MirOpX),
    /// Two-address ALU op (`dst = dst op src`).
    TwoAddrAlu(ExecBin, ExecW),
    /// Checked `add` + `jb`/`jo` trap fusion.
    AddTrap(ExecSg, ExecW),
    /// Checked `sub` + `jb`/`jo` trap fusion.
    SubTrap(ExecSg, ExecW),
    /// Checked `imul`/`mul` + `jo` trap fusion.
    ImulTrap(ExecSg, ExecW),
    /// Guarded `cqo`/`cdq` + `idiv` / `div` (`is_rem` selects remainder in `rdx`).
    CqoIdiv(ExecSg, ExecW, bool),
    /// Variable shift with count in `rcx`/`cl`.
    ShiftCl(ExecBin, ExecSg, ExecW),
    /// Folded `lea dst, [base + idx * scale + disp]`.
    LeaAddr,
    /// `lzcnt dst, src`.
    Lzcnt(ExecW),
    /// `tzcnt dst, src`.
    Tzcnt(ExecW),
    /// `popcnt dst, src`.
    Popcnt(ExecW),
    /// `bswap dst`.
    Bswap(ExecW),
    /// Castagnoli SSE4.2 `crc32 dst, src`.
    Crc32c(ExecW),
}

/// Symbolic reading of `X64SelOp` into `pcb::sim::rule::SymOp`.
pub open(pub) ghost fn x64_sel_op_to_sym_op(op: X64SelOp) -> SymOp {
    match op {
        X64SelOp::Mir(m) => mir_op_to_sym_op(m),
        X64SelOp::TwoAddrAlu(b, w) => SymOp::Word(b, w),
        X64SelOp::AddTrap(_, w) => SymOp::Word(Bin::Add, w),
        X64SelOp::SubTrap(_, w) => SymOp::Word(Bin::Sub, w),
        X64SelOp::ImulTrap(_, w) => SymOp::Word(Bin::Mul, w),
        X64SelOp::CqoIdiv(sg, w, is_rem) => {
            SymOp::WordSg(if is_rem { Bin::Rem } else { Bin::Div }, sg, w)
        }
        X64SelOp::ShiftCl(b, sg, w) => match b {
            Bin::Shr => SymOp::WordSg(Bin::Shr, sg, w),
            _ => SymOp::Word(b, w),
        },
        X64SelOp::LeaAddr => SymOp::Ext(KEY_X64_LEA_ADDR),
        X64SelOp::Lzcnt(w) => SymOp::Ext(match w {
            W::W32 => KEY_X64_LZCNT32,
            _ => KEY_X64_LZCNT64,
        }),
        X64SelOp::Tzcnt(w) => SymOp::Ext(match w {
            W::W32 => KEY_X64_TZCNT32,
            _ => KEY_X64_TZCNT64,
        }),
        X64SelOp::Popcnt(w) => SymOp::Ext(match w {
            W::W32 => KEY_X64_POPCNT32,
            _ => KEY_X64_POPCNT64,
        }),
        X64SelOp::Bswap(w) => SymOp::Ext(match w {
            W::W32 => KEY_X64_BSWAP32,
            _ => KEY_X64_BSWAP64,
        }),
        X64SelOp::Crc32c(w) => SymOp::Ext(match w {
            W::W8 => KEY_X64_CRC32C_B,
            W::W16 => KEY_X64_CRC32C_H,
            W::W32 => KEY_X64_CRC32C_W,
            W::W64 => KEY_X64_CRC32C_Q,
        }),
    }
}

/// Pointwise embedding of a sequence of Core `Val`s into `MirVal`s.
pub open(pub) ghost fn embed_core_vals(vs: Seq<Val>) -> (out: Seq<MirVal>)
    ensures out.len() == vs.len()
    decreases vs.len()
{
    if vs.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(embed_core_val(vs.index_at(0)), embed_core_vals(vs.subrange(1, vs.len())))
    }
}

/// Lifts a Core `Step<Val, CoreTrace>` produced by a trap/arith helper into `Step<MirVal, MirSt>`.
pub open(pub) ghost fn lift_core_step_to_mir(
    step: Step<Val, CoreTrace>,
    st: MirSt,
) -> Step<MirVal, MirSt> {
    match step {
        Step::Next(vs, tr) => Step::Next(
            embed_core_vals(vs),
            MirSt {
                mem: st.mem,
                regions: st.regions,
                region_val: st.region_val,
                frozen: st.frozen,
                trace: tr,
            },
        ),
        Step::Trap(k) => Step::Trap(k),
        Step::Exhausted => Step::Exhausted,
        Step::Stuck => Step::Stuck,
    }
}

/// Operational step of one `x64.sel` instruction over `MirVal` and `MirSt`.
pub open(pub) ghost fn x64_sel_step_op<X: Exts>(
    op: X64SelOp,
    args: Seq<MirVal>,
    st: MirSt,
) -> Step<MirVal, MirSt> {
    match op {
        X64SelOp::Mir(m) => MirD::<DefaultOracle, X>::op(m, args, st),
        X64SelOp::TwoAddrAlu(b, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(wa, x), MirVal::Word64(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            let pk = match b {
                                Bin::And | Bin::Or | Bin::Xor => PrimKey::Bitwise(b, w),
                                _ => PrimKey::ArithWrap(b, Sg::U, w),
                            };
                            match eval_wrap_bin(b, w, pk, x, y) {
                                Option::Some(res) => {
                                    Step::Next(Seq::singleton(MirVal::Word64(w, res)), st)
                                }
                                Option::None => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::AddTrap(sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(wa, x), MirVal::Word64(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            lift_core_step_to_mir(eval_x64_add_trap(sg, w, x, y, st.trace), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::SubTrap(sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(wa, x), MirVal::Word64(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            lift_core_step_to_mir(eval_x64_sub_trap(sg, w, x, y, st.trace), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::ImulTrap(sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(wa, x), MirVal::Word64(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            lift_core_step_to_mir(eval_x64_imul_trap(sg, w, x, y, st.trace), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::CqoIdiv(sg, w, is_rem) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(wa, x), MirVal::Word64(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            lift_core_step_to_mir(
                                eval_x64_cqo_idiv(sg, w, is_rem, x, y, st.trace),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::ShiftCl(b, sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(wa, x), MirVal::Word64(_, cnt)) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            let pk = PrimKey::ArithWrap(b, sg, w);
                            match eval_wrap_bin(b, w, pk, x, cnt) {
                                Option::Some(res) => {
                                    Step::Next(Seq::singleton(MirVal::Word64(w, res)), st)
                                }
                                Option::None => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::LeaAddr => {
            if args.len() != 4 {
                Step::Stuck
            } else {
                match (
                    args.index_at(0),
                    args.index_at(1),
                    args.index_at(2),
                    args.index_at(3),
                ) {
                    (
                        MirVal::Word64(W::W64, base),
                        MirVal::Word64(W::W64, idx),
                        MirVal::Word64(_, sh),
                        MirVal::Word64(W::W64, disp),
                    ) => {
                        let addr = (base + idx * 2.pow(sh % 4) + disp) % W::W64.modulus();
                        Step::Next(Seq::singleton(MirVal::Word64(W::W64, addr)), st)
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Lzcnt(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    MirVal::Word64(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(
                                Seq::singleton(MirVal::Word64(w, k_lzcnt_nat(w, x))),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Tzcnt(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    MirVal::Word64(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(
                                Seq::singleton(MirVal::Word64(w, k_tzcnt_nat(w, x))),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Popcnt(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    MirVal::Word64(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(
                                Seq::singleton(MirVal::Word64(w, k_popcnt_nat(w, x))),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Bswap(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    MirVal::Word64(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(
                                Seq::singleton(MirVal::Word64(w, k_bswap_nat(w, x))),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Crc32c(w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (MirVal::Word64(W::W32, crc), MirVal::Word64(wd, data)) => {
                        if wd != w {
                            Step::Stuck
                        } else {
                            Step::Next(
                                Seq::singleton(MirVal::Word64(W::W32, k_crc32c_nat(w, crc, data))),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
    }
}

/// The `x64.sel` instruction-selected x86-64 dialect over virtual registers.
pub ghost struct X64SelD<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> GhostDialect for X64SelD<Wo, X> {
    type Val = MirVal;
    type St = MirSt;
    type Op = X64SelOp;
    type Ty = MirRegTy;
    type Spec = MirFunSpec;

    open(pub) fn op(o: X64SelOp, args: Seq<MirVal>, s: MirSt) -> Step<MirVal, MirSt> {
        x64_sel_step_op::<X>(o, args, s)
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

impl<Wo: Oracle, X: Exts> DialectReq for X64SelD<Wo, X> {
    open(pub) fn req(spec: MirFunSpec, args: Seq<MirVal>, s: MirSt) -> Prop {
        MirD::<Wo, X>::req(spec, args, s)
    }
}

impl<Wo: Oracle, X: Exts> DialectBoundary for X64SelD<Wo, X> {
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

    open(pub) fn spec_matches_iface(fd: &Fun<X64SelD<Wo, X>>, i: &MachIface) -> Prop {
        fd.arity == i.arity && fd.spec.pre_clauses == i.pre_clauses
    }

    law entry_implies_req(fd, i, f, args, s, abs_args, tr)
        by crush([
            X64SelD::<Wo, X>::spec_matches_iface,
            X64SelD::<Wo, X>::entry_repr,
            X64SelD::<Wo, X>::req,
            MirD::<Wo, X>::entry_implies_req,
        ]);
}

impl<Wo: Oracle, X: Exts> Composes for X64SelD<Wo, X> {
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface) {
        by crush([
            composes_of_realizable_det::<A, X64SelD<Wo, X>, B>(i),
            X64SelD::<Wo, X>::may_exhaust,
            X64SelD::<Wo, X>::entry_repr,
            X64SelD::<Wo, X>::ret_repr,
        ])
    }
}

impl<Wo: Oracle, X: Exts> ExecDialect for X64SelD<Wo, X> {
    type ValX = MirValX;
    type OpX = X64SelOpX;
    type TyX = MirRegTyX;
    type SpecX = MirFunSpecX;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "x64.sel"
    {
        "x64.sel"
    }
}

// ---- `x64.phys` Dialect (`X64PhysSt`, `X64PhysOp`, `X64FunSpec`, `X64PhysD`) ------------------------

/// Default canonical Linux x86-64 stack-guard base virtual address (`0x7FFF_F7FF_F000`).
pub ghost const X64_DEFAULT_GUARD_BASE: Nat = 0x7FFFF7FFF000;

/// Default canonical Linux x86-64 stack-guard byte length (`4096`, minimum thread guard).
pub ghost const X64_DEFAULT_GUARD_LEN: Nat = 4096;

/// Default canonical Linux x86-64 mapped stack base virtual address (`0x7FFF_F800_0000`).
pub ghost const X64_DEFAULT_STACK_BASE: Nat = 0x7FFFF8000000;

/// Default canonical Linux x86-64 mapped stack byte length (`8 MiB`).
pub ghost const X64_DEFAULT_STACK_LEN: Nat = 0x800000;

/// Physical x86-64 machine state recording world trace, mapped stack `[stack_base, stack_base + stack_len)`,
/// and unmapped stack guard `[guard_base, guard_base + guard_len)` (`guard_len >= 4096`).
pub ghost struct X64PhysSt {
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

impl X64PhysSt {
    /// Canonical boundary physical state with default Linux x86-64 stack/guard geometry and trace `tr`.
    pub open(pub) fn of_trace(tr: CoreTrace) -> (st: X64PhysSt)
        ensures st.trace == tr
            && st.stack_base == X64_DEFAULT_STACK_BASE
            && st.stack_len == X64_DEFAULT_STACK_LEN
            && st.guard_base == X64_DEFAULT_GUARD_BASE
            && st.guard_len == X64_DEFAULT_GUARD_LEN
    {
        X64PhysSt {
            trace: tr,
            stack_base: X64_DEFAULT_STACK_BASE,
            stack_len: X64_DEFAULT_STACK_LEN,
            guard_base: X64_DEFAULT_GUARD_BASE,
            guard_len: X64_DEFAULT_GUARD_LEN,
        }
    }
}

/// guard-page overlap predicate:
/// returns `true` iff any byte of `[addr, addr + sz)` overlaps `[st.guard_base, st.guard_base + st.guard_len)`,
/// independent of which base register (`rsp`, `rbp`, or any GPR) formed `addr`.
pub open(pub) ghost fn x64_in_stack_guard(st: X64PhysSt, addr: Nat, sz: Nat) -> (hit: bool)
    ensures hit <==> (0 < sz && 0 < st.guard_len && addr < st.guard_base + st.guard_len && st.guard_base < addr + sz)
{
    0 < sz && 0 < st.guard_len && addr < st.guard_base + st.guard_len && st.guard_base < addr + sz
}

/// Effective unsigned address `base + off` clamped at `0` on negative underflow.
pub open(pub) ghost fn x64_phys_eff_addr(base: Nat, off: Int) -> (addr: Nat)
    ensures ((base as Int) + off >= 0 ==> (addr as Int) == (base as Int) + off)
        && ((base as Int) + off < 0 ==> addr == 0)
{
    let sum = (base as Int) + off;
    if sum < 0 { 0 } else { sum as Nat }
}

/// Physical x86-64 operations (`x64.phys`).
///
/// Every data memory access (`MovLoadPhys`, `MovStorePhys`, `ProbeTouch`) checks `x64_in_stack_guard`
/// first regardless of `base_reg` and yields `Step::Exhausted` on any guard overlap.
pub ghost enum X64PhysOp {
    /// Selected x86-64 scalar/ALU/memory operation.
    Sel(X64SelOp),
    /// Physical register/stack load `mov dst, [base + disp]` checking `x64_in_stack_guard`.
    MovLoadPhys(W, Nat, Int),
    /// Physical register/stack store `mov [base + disp], src` checking `x64_in_stack_guard`.
    MovStorePhys(W, Nat, Int),
    /// In-block conditional trap (`jcc` -> out-of-line `ud2`) with optional `Abort(u16)` tag in `rdi`/`rax`.
    TrapIf(TrapKind, Option<Nat>),
    /// Stack-probe touch `or qword [rsp], 0` of `sz` bytes checking `x64_in_stack_guard`.
    ProbeTouch(Nat),
}

/// Executable mirror of `X64PhysOp` quoting 1-to-1 to `crate::x64::dialect::X64PhysOp`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(crate::x64::dialect::X64PhysOp)]
pub enum X64PhysOpX {
    /// Selected x86-64 operation.
    Sel(X64SelOpX),
    /// Physical memory load `(width, base_reg, byte_off)`.
    MovLoadPhys(ExecW, u32, i64),
    /// Physical memory store `(width, base_reg, byte_off)`.
    MovStorePhys(ExecW, u32, i64),
    /// In-block conditional trap `(kind, abort_code)`.
    TrapIf(TrapKind, Option<u64>),
    /// Stack-probe touch `or qword [rsp], 0` of `sz` bytes.
    ProbeTouch(u32),
}

/// Physical x86-64 function specification carrying `MachIface` preconditions, return arity,
/// certified frame byte size, and stack-probe flag.
pub ghost struct X64FunSpec {
    /// Entry parameter arity.
    pub arity: Nat,
    /// Return value arity.
    pub ret_arity: Nat,
    /// Entry `requires` clauses matching `MachIface.pre_clauses`.
    pub pre_clauses: Seq<Clause>,
    /// Certified local stack frame size in bytes (maintaining 16-byte `rsp` alignment before `call`).
    pub frame_bytes: Nat,
    /// Whether this function emits the certified 4 KiB `r11`-counted stack-probe prologue (mandatory for `frame_bytes > 4096`).
    pub has_probe: bool,
}

/// Executable mirror of `X64FunSpec` quoting 1-to-1 to `crate::x64::dialect::X64FunSpec`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(crate::x64::dialect::X64FunSpec)]
pub struct X64FunSpecX {
    /// Entry parameter arity.
    pub arity: u32,
    /// Return value arity.
    pub ret_arity: u32,
    /// Entry `requires` clauses mirroring `X64FunSpec.pre_clauses`.
    pub pre_clauses: Vec<ExecClause>,
    /// Certified local stack frame size in bytes.
    pub frame_bytes: u32,
    /// Whether this function carries a 4 KiB stack-probe prologue.
    pub has_probe: bool,
}

impl Drop for X64FunSpecX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let X64FunSpecX {
            arity: _,
            ret_arity: _,
            pre_clauses,
            frame_bytes: _,
            has_probe: _,
        } = self;
        let _ = pre_clauses;
    }
}

impl X64FunSpecX {
    /// Constructs a new `X64FunSpecX` for a physical x86-64 function.
    pub fn new(
        arity: u32,
        ret_arity: u32,
        pre_clauses: Vec<ExecClause>,
        frame_bytes: u32,
        has_probe: bool,
    ) -> (spec: X64FunSpecX)
        ensures spec.arity == arity
            && spec.ret_arity == ret_arity
            && spec.frame_bytes == frame_bytes
            && spec.has_probe == has_probe
    {
        X64FunSpecX {
            arity,
            ret_arity,
            pre_clauses,
            frame_bytes,
            has_probe,
        }
    }
}

/// Executes a selected `X64SelOp` directly over canonical `Val` values and `X64PhysSt`.
pub open(pub) ghost fn x64_phys_step_sel<X: Exts>(
    sop: X64SelOp,
    args: Seq<Val>,
    st: X64PhysSt,
) -> Step<Val, X64PhysSt> {
    let upd_st = |tr: CoreTrace| -> X64PhysSt {
        X64PhysSt {
            trace: tr,
            stack_base: st.stack_base,
            stack_len: st.stack_len,
            guard_base: st.guard_base,
            guard_len: st.guard_len,
        }
    };
    match sop {
        X64SelOp::Mir(m) => {
            let tagged = Tagged {
                op: mir_op_to_core_op(m),
                tag: SurfTag::CondSelect,
            };
            match core_step_op::<X>(tagged, args, st.trace) {
                Step::Next(vs, tr) => Step::Next(vs, upd_st(tr)),
                Step::Trap(k) => Step::Trap(k),
                Step::Exhausted => Step::Exhausted,
                Step::Stuck => Step::Stuck,
            }
        }
        X64SelOp::TwoAddrAlu(b, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(wa, x), Val::Word(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            let pk = match b {
                                Bin::And | Bin::Or | Bin::Xor => PrimKey::Bitwise(b, w),
                                _ => PrimKey::ArithWrap(b, Sg::U, w),
                            };
                            match eval_wrap_bin(b, w, pk, x, y) {
                                Option::Some(res) => Step::Next(Seq::singleton(Val::Word(w, res)), st),
                                Option::None => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::AddTrap(sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(wa, x), Val::Word(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            match eval_x64_add_trap(sg, w, x, y, st.trace) {
                                Step::Next(vs, tr) => Step::Next(vs, upd_st(tr)),
                                Step::Trap(k) => Step::Trap(k),
                                Step::Exhausted => Step::Exhausted,
                                Step::Stuck => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::SubTrap(sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(wa, x), Val::Word(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            match eval_x64_sub_trap(sg, w, x, y, st.trace) {
                                Step::Next(vs, tr) => Step::Next(vs, upd_st(tr)),
                                Step::Trap(k) => Step::Trap(k),
                                Step::Exhausted => Step::Exhausted,
                                Step::Stuck => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::ImulTrap(sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(wa, x), Val::Word(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            match eval_x64_imul_trap(sg, w, x, y, st.trace) {
                                Step::Next(vs, tr) => Step::Next(vs, upd_st(tr)),
                                Step::Trap(k) => Step::Trap(k),
                                Step::Exhausted => Step::Exhausted,
                                Step::Stuck => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::CqoIdiv(sg, w, is_rem) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(wa, x), Val::Word(wb, y)) => {
                        if wa != w || wb != w {
                            Step::Stuck
                        } else {
                            match eval_x64_cqo_idiv(sg, w, is_rem, x, y, st.trace) {
                                Step::Next(vs, tr) => Step::Next(vs, upd_st(tr)),
                                Step::Trap(k) => Step::Trap(k),
                                Step::Exhausted => Step::Exhausted,
                                Step::Stuck => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::ShiftCl(b, sg, w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(wa, x), Val::Word(_, cnt)) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            let pk = PrimKey::ArithWrap(b, sg, w);
                            match eval_wrap_bin(b, w, pk, x, cnt) {
                                Option::Some(res) => Step::Next(Seq::singleton(Val::Word(w, res)), st),
                                Option::None => Step::Stuck,
                            }
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::LeaAddr => {
            if args.len() != 4 {
                Step::Stuck
            } else {
                match (
                    args.index_at(0),
                    args.index_at(1),
                    args.index_at(2),
                    args.index_at(3),
                ) {
                    (
                        Val::Word(W::W64, base),
                        Val::Word(W::W64, idx),
                        Val::Word(_, sh),
                        Val::Word(W::W64, disp),
                    ) => {
                        let addr = (base + idx * 2.pow(sh % 4) + disp) % W::W64.modulus();
                        Step::Next(Seq::singleton(Val::Word(W::W64, addr)), st)
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Lzcnt(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Word(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(Seq::singleton(Val::Word(w, k_lzcnt_nat(w, x))), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Tzcnt(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Word(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(Seq::singleton(Val::Word(w, k_tzcnt_nat(w, x))), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Popcnt(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Word(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(Seq::singleton(Val::Word(w, k_popcnt_nat(w, x))), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Bswap(w) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Word(wa, x) => {
                        if wa != w {
                            Step::Stuck
                        } else {
                            Step::Next(Seq::singleton(Val::Word(w, k_bswap_nat(w, x))), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64SelOp::Crc32c(w) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match (args.index_at(0), args.index_at(1)) {
                    (Val::Word(W::W32, crc), Val::Word(wd, data)) => {
                        if wd != w {
                            Step::Stuck
                        } else {
                            Step::Next(
                                Seq::singleton(Val::Word(W::W32, k_crc32c_nat(w, crc, data))),
                                st,
                            )
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
    }
}

/// Operational step of one `x64.phys` instruction over canonical `Val` and `X64PhysSt`.
pub open(pub) ghost fn x64_phys_step_op<X: Exts>(
    op: X64PhysOp,
    args: Seq<Val>,
    st: X64PhysSt,
) -> Step<Val, X64PhysSt> {
    match op {
        X64PhysOp::Sel(sop) => x64_phys_step_sel::<X>(sop, args, st),
        X64PhysOp::MovLoadPhys(w, _base_reg, off) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Ptr(base) => {
                        let addr = x64_phys_eff_addr(base, off);
                        if x64_in_stack_guard(st, addr, w.bits() / 8) {
                            Step::Exhausted
                        } else {
                            Step::Next(Seq::singleton(Val::Word(w, 0)), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64PhysOp::MovStorePhys(w, _base_reg, off) => {
            if args.len() != 2 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Ptr(base) => {
                        let addr = x64_phys_eff_addr(base, off);
                        if x64_in_stack_guard(st, addr, w.bits() / 8) {
                            Step::Exhausted
                        } else {
                            Step::Next(Seq::empty(), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64PhysOp::TrapIf(kind, _abort_code) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Bool(cond) => {
                        if cond {
                            Step::Trap(kind)
                        } else {
                            Step::Next(Seq::empty(), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
        X64PhysOp::ProbeTouch(sz) => {
            if args.len() != 1 {
                Step::Stuck
            } else {
                match args.index_at(0) {
                    Val::Ptr(sp_addr) => {
                        if x64_in_stack_guard(st, sp_addr, sz) {
                            Step::Exhausted
                        } else {
                            Step::Next(Seq::empty(), st)
                        }
                    }
                    _ => Step::Stuck,
                }
            }
        }
    }
}

/// The `x64.phys` physical x86-64 dialect over registers (`rax..r15`, `rsp`, RFLAGS) and
/// stack slots.
pub ghost struct X64PhysD<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> GhostDialect for X64PhysD<Wo, X> {
    type Val = Val;
    type St = X64PhysSt;
    type Op = X64PhysOp;
    type Ty = MirRegTy;
    type Spec = X64FunSpec;

    open(pub) fn op(o: X64PhysOp, args: Seq<Val>, s: X64PhysSt) -> Step<Val, X64PhysSt> {
        x64_phys_step_op::<X>(o, args, s)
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

    open(pub) fn ext_call(eid: ExternId, args: Seq<Val>, s: X64PhysSt) -> Step<Val, X64PhysSt> {
        let ans = Wo::answer(s.trace, eid, args);
        let ev = TraceEvent {
            ext: eid,
            args: Vals::of_seq(args),
            answer: Vals::of_seq(ans),
        };
        Step::Next(
            ans,
            X64PhysSt {
                trace: s.trace.push(ev),
                stack_base: s.stack_base,
                stack_len: s.stack_len,
                guard_base: s.guard_base,
                guard_len: s.guard_len,
            },
        )
    }
}

/// Decidable check that a `Term<X64PhysD>` matches return arity `ret_arity`.
pub open(pub) ghost fn x64_term_ret_arity_ok<Wo: Oracle, X: Exts>(
    ret_arity: Nat,
    term: Term<X64PhysD<Wo, X>>,
) -> bool {
    match term {
        Term::Return(rets) => rets.len() == ret_arity,
        _ => true,
    }
}

/// Decidable check that a `Block<X64PhysD>` terminator matches `ret_arity`.
pub open(pub) ghost fn x64_block_ret_arity_ok<Wo: Oracle, X: Exts>(
    ret_arity: Nat,
    blk: Block<X64PhysD<Wo, X>>,
) -> bool {
    x64_term_ret_arity_ok::<Wo, X>(ret_arity, blk.term)
}

/// Decidable check that every block in `fp: &Fun<X64PhysD>` matches `ret_arity`.
pub open(pub) ghost fn x64_fun_ret_arity_ok<Wo: Oracle, X: Exts>(
    fp: &Fun<X64PhysD<Wo, X>>,
    ret_arity: Nat,
) -> bool {
    fp.blocks.all(|_bid: Nat, blk: Block<X64PhysD<Wo, X>>| {
        x64_block_ret_arity_ok::<Wo, X>(ret_arity, blk)
    })
}

impl<Wo: Oracle, X: Exts> DialectReq for X64PhysD<Wo, X> {
    open(pub) fn req(spec: X64FunSpec, args: Seq<Val>, s: X64PhysSt) -> Prop {
        s == X64PhysSt::of_trace(s.trace) && eval_pre_clauses(spec.pre_clauses, args, s.trace)
    }
}

impl<Wo: Oracle, X: Exts> DialectBoundary for X64PhysD<Wo, X> {
    open(pub) fn entry_repr(
        i: &MachIface,
        _f: FunId,
        args: Seq<Val>,
        st: X64PhysSt,
        abs_args: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        args == abs_args
            && st == X64PhysSt::of_trace(abs_tr)
            && args.len() == i.arity
            && eval_pre_clauses(i.pre_clauses, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &MachIface,
        _f: FunId,
        _init_args: Seq<Val>,
        st0: X64PhysSt,
        ret_vals: Seq<Val>,
        st1: X64PhysSt,
        abs_ret: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        ret_vals == abs_ret
            && st1
                == X64PhysSt {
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

    open(pub) fn spec_matches_iface(fd: &Fun<X64PhysD<Wo, X>>, i: &MachIface) -> Prop {
        fd.arity == i.arity
            && fd.spec.ret_arity == i.ret_arity
            && fd.spec.pre_clauses == i.pre_clauses
            && x64_fun_ret_arity_ok(fd, i.ret_arity) == true
    }

    law entry_implies_req(fd, i, f, args, s, abs_args, tr)
        by crush([
            X64PhysD::<Wo, X>::spec_matches_iface,
            X64PhysD::<Wo, X>::entry_repr,
            X64PhysD::<Wo, X>::req,
        ]);
}

impl<Wo: Oracle, X: Exts> Composes for X64PhysD<Wo, X> {
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface) {
        by crush([
            composes_of_realizable_det::<A, X64PhysD<Wo, X>, B>(i),
            X64PhysD::<Wo, X>::may_exhaust,
            X64PhysD::<Wo, X>::entry_repr,
            X64PhysD::<Wo, X>::ret_repr,
        ])
    }
}

impl<Wo: Oracle, X: Exts> ExecDialect for X64PhysD<Wo, X> {
    type ValX = ExecVal;
    type OpX = X64PhysOpX;
    type TyX = MirRegTyX;
    type SpecX = X64FunSpecX;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "x64.phys"
    {
        "x64.phys"
    }
}

/// guard-exhaustion refinement relation (`allow_exhaust == true`) between `MirD` and `X64PhysD`.
pub open(pub) ghost fn x64_phys_exhaust_rel<Wo: Oracle, X: Exts>(
    p_mir: &Prog<MirD<Wo, X>>,
) -> Rel<MirD<Wo, X>, X64PhysD<Wo, X>> {
    let p_snap = *p_mir;
    Rel {
        funs: |f: FunId| f,
        init: move |f: FunId, a: Seq<MirVal>, s: MirSt, b: Seq<Val>, t: X64PhysSt| -> Prop {
            prog_req(&p_snap, f, a, s)
                && list_rel2(|va: MirVal, vb: Val| -> Prop { project_mir_val(va) == vb }, a, b)
                && s.trace == t.trace
                && t == X64PhysSt::of_trace(t.trace)
        },
        out: |_f: FunId,
              _a: Seq<MirVal>,
              _s: MirSt,
              _b: Seq<Val>,
              t0: X64PhysSt,
              o_mir: Out<MirD<Wo, X>>,
              o_phys: Out<X64PhysD<Wo, X>>|
         -> Prop {
            match (o_mir, o_phys) {
                (Out::Stuck, Out::Stuck) => true,
                (Out::Stuck, _) => false,
                (_, Out::Stuck) => false,
                (_, Out::Exhausted) => true,
                (Out::Ret(ra, sa), Out::Ret(rb, tb)) => {
                    list_rel2(|va: MirVal, vb: Val| -> Prop { project_mir_val(va) == vb }, ra, rb)
                        && sa.trace == tb.trace
                        && tb.stack_base == t0.stack_base
                        && tb.stack_len == t0.stack_len
                        && tb.guard_base == t0.guard_base
                        && tb.guard_len == t0.guard_len
                }
                (Out::Trapped(ta), Out::Trapped(tb)) => ta == tb,
                _ => false,
            }
        },
    }
}

/// guard-access exhaustion law for `MovLoadPhys` regardless of base register (`rsp`, `rbp`, or GPR).
pub law x64_load_guard_exhausts<X: Exts>(
    w: W,
    base_reg: Nat,
    off: Int,
    base: Nat,
    st: X64PhysSt,
)
    requires x64_in_stack_guard(st, x64_phys_eff_addr(base, off), w.bits() / 8) == true
    ensures x64_phys_step_op::<X>(
        X64PhysOp::MovLoadPhys(w, base_reg, off),
        Seq::singleton(Val::Ptr(base)),
        st,
    ) == Step::Exhausted
    by crush([x64_phys_step_op]);

/// guard-access exhaustion law for `MovStorePhys` regardless of base register.
pub law x64_store_guard_exhausts<X: Exts>(
    w: W,
    base_reg: Nat,
    off: Int,
    base: Nat,
    v: Val,
    st: X64PhysSt,
)
    requires x64_in_stack_guard(st, x64_phys_eff_addr(base, off), w.bits() / 8) == true
    ensures x64_phys_step_op::<X>(
        X64PhysOp::MovStorePhys(w, base_reg, off),
        Seq::from([Val::Ptr(base), v]),
        st,
    ) == Step::Exhausted
    by crush([x64_phys_step_op]);

/// guard-access exhaustion law for `ProbeTouch` (`or qword [rsp], 0`).
pub law x64_probe_guard_exhausts<X: Exts>(sp_addr: Nat, sz: Nat, st: X64PhysSt)
    requires x64_in_stack_guard(st, sp_addr, sz) == true
    ensures x64_phys_step_op::<X>(
        X64PhysOp::ProbeTouch(sz),
        Seq::singleton(Val::Ptr(sp_addr)),
        st,
    ) == Step::Exhausted
    by crush([x64_phys_step_op]);
