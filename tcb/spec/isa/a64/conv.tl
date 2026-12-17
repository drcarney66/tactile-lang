//! AArch64 (A64) architectural register numbering, calling convention, and extension helpers (`tcb/spec/isa/a64/conv.tl`).
//! Defines `x0`–`x30`, `sp`, `pc`, `NZCV`, `cntvct_el0`, the AAPCS64 `Conv` record, and `k_clz`, `k_rbit`, `k_crc32`, `k_crc32c`.

use crate::spec::machine::rtl::{CRC32_IEEE_POLY, CRC32C_POLY};
pub use crate::spec::machine::state::{Conv, Reg, State, SyscallConv, reg_get};
use crate::spec::machine::word::{Size, w_clz, w_crc32, w_rbit, word, word_nat, word_u64};

/// General-purpose argument / return / abort-code register `x0`.
pub ghost const A64_X0: Reg = 0;
/// Secondary return register `x1`.
pub ghost const A64_X1: Reg = 1;
/// Indirect-return location / Linux syscall-number register `x8`.
pub ghost const A64_X8: Reg = 8;
/// Stack-probe loop counter scratch register `x9`.
pub ghost const A64_X9: Reg = 9;
/// Apple Darwin platform-reserved register `x18`.
pub ghost const A64_X18: Reg = 18;
/// First callee-saved register `x19`.
pub ghost const A64_X19: Reg = 19;
/// Frame pointer register `x29` (`fp`).
pub ghost const A64_FP: Reg = 29;
/// Link register `x30` (`lr`).
pub ghost const A64_LR: Reg = 30;
/// Architectural stack pointer `sp`.
pub ghost const A64_SP: Reg = 31;
/// Architectural program counter `pc`.
pub ghost const A64_PC: Reg = 32;
/// PSTATE Negative condition flag `N`.
pub ghost const A64_N: Reg = 33;
/// PSTATE Zero condition flag `Z`.
pub ghost const A64_Z: Reg = 34;
/// PSTATE Carry condition flag `C`.
pub ghost const A64_C: Reg = 35;
/// PSTATE Overflow condition flag `V`.
pub ghost const A64_V: Reg = 36;
/// Virtual timer counter system register `CNTVCT_EL0` (`mrs x_t, cntvct_el0`).
pub ghost const A64_CNTVCT_EL0: Reg = 37;
/// Reads `CNTVCT_EL0` from machine state `s` as a 64-bit counter.
pub open(pub) ghost fn cntvct_el0(s: &State) -> (t: u64) ensures (t as Nat) == word_nat(reg_get(&s.regs, A64_CNTVCT_EL0)) { u64::narrow(word_nat(reg_get(&s.regs, A64_CNTVCT_EL0))) }
/// 64-bit count-leading-zeros value semantics for `clz x_d, x_n`.
pub open(pub) ghost fn k_clz(x: u64) -> (n: u64) ensures (n as Nat) == word_nat(w_clz(Size::B64, word_u64(x))) { u64::narrow(word_nat(w_clz(Size::B64, word_u64(x)))) }
/// 64-bit bit-reverse value semantics for `rbit x_d, x_n`.
pub open(pub) ghost fn k_rbit(x: u64) -> (r: u64) ensures (r as Nat) == word_nat(w_rbit(Size::B64, word_u64(x))) { u64::narrow(word_nat(w_rbit(Size::B64, word_u64(x)))) }
/// IEEE 802.3 `crc32{b,h,w,x}` value semantics folding `sz` low bytes of `data` into `crc`.
pub open(pub) ghost fn k_crc32(crc: u32, data: u64, sz: Size) -> (r: u32) ensures (r as Nat) == word_nat(w_crc32(CRC32_IEEE_POLY, sz, word(crc as Nat), word_u64(data))) { u32::narrow(word_nat(w_crc32(CRC32_IEEE_POLY, sz, word(crc as Nat), word_u64(data)))) }
/// Castagnoli `crc32c{b,h,w,x}` value semantics folding `sz` low bytes of `data` into `crc`.
pub open(pub) ghost fn k_crc32c(crc: u32, data: u64, sz: Size) -> (r: u32) ensures (r as Nat) == word_nat(w_crc32(CRC32C_POLY, sz, word(crc as Nat), word_u64(data))) { u32::narrow(word_nat(w_crc32(CRC32C_POLY, sz, word(crc as Nat), word_u64(data)))) }
/// AAPCS64 calling, frame, trap, and Linux `svc #0` convention (`Isa::conv`).
pub open(pub) ghost fn conv() -> (c: Conv) ensures c.pc_reg == A64_PC && c.sp_reg == A64_SP && c.sp_align == 16 && !c.call_pushes_ret && c.macos_syscall.is_none() {
    Conv {
        pc_reg: A64_PC, sp_reg: A64_SP, fp_reg: A64_FP, link_reg: Some(A64_LR), arg_regs: Seq::from([0, 1, 2, 3, 4, 5, 6, 7]), ret_regs: Seq::from([0, 1]),
        indirect_ret_reg: Some(A64_X8), abort_code_reg: A64_X0, probe_scratch_reg: A64_X9, callee_saved: Seq::from([19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]),
        sp_align: 16, red_zone: 0, call_pushes_ret: false,
        linux_syscall: Some(SyscallConv { sysno_reg: A64_X8, arg_regs: Seq::from([0, 1, 2, 3, 4, 5]), ret_reg: A64_X0, clobbered_regs: Seq::empty() }), macos_syscall: None,
    }
}
