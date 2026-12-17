//! x86-64 architectural register numbering, System V AMD64 convention, and extension helpers (`tcb/spec/isa/x64/conv.tl`).
//! Defines `rax`–`r15`, `rip`, `RFLAGS`, `tsc`, the SysV `Conv` record, and `k_clz`, `k_ctz`, `k_popcnt`, `k_bswap`, `k_crc32c`, `rdtsc`.

use crate::spec::machine::rtl::CRC32C_POLY;
pub use crate::spec::machine::state::{Conv, Reg, State, SyscallConv, reg_get};
use crate::spec::machine::word::{Size, w_bswap, w_clz, w_crc32, w_ctz, w_popcnt, word, word_nat, word_u64};

/// Accumulator / primary return / Linux syscall-number register `rax` (`0`).
pub ghost const X64_RAX: Reg = 0;
/// Fourth argument / shift-count / `syscall`-clobbered register `rcx` (`1`).
pub ghost const X64_RCX: Reg = 1;
/// Third argument / secondary return / high dividend/product register `rdx` (`2`).
pub ghost const X64_RDX: Reg = 2;
/// Callee-saved general-purpose register `rbx` (`3`).
pub ghost const X64_RBX: Reg = 3;
/// Architectural stack pointer `rsp` (`4`).
pub ghost const X64_RSP: Reg = 4;
/// Callee-saved frame pointer `rbp` (`5`).
pub ghost const X64_RBP: Reg = 5;
/// Second integer argument register `rsi` (`6`).
pub ghost const X64_RSI: Reg = 6;
/// First integer argument / indirect-return / abort-code register `rdi` (`7`).
pub ghost const X64_RDI: Reg = 7;
/// Fifth integer argument / fifth syscall-argument register `r8` (`8`).
pub ghost const X64_R8: Reg = 8;
/// Sixth integer argument / sixth syscall-argument register `r9` (`9`).
pub ghost const X64_R9: Reg = 9;
/// Caller-saved / Linux fourth syscall-argument register `r10` (`10`).
pub ghost const X64_R10: Reg = 10;
/// Caller-saved / stack-probe counter / `syscall`-clobbered register `r11` (`11`).
pub ghost const X64_R11: Reg = 11;
/// Callee-saved general-purpose register `r12` (`12`).
pub ghost const X64_R12: Reg = 12;
/// Callee-saved general-purpose register `r13` (`13`).
pub ghost const X64_R13: Reg = 13;
/// Callee-saved general-purpose register `r14` (`14`).
pub ghost const X64_R14: Reg = 14;
/// Callee-saved general-purpose register `r15` (`15`).
pub ghost const X64_R15: Reg = 15;
/// Architectural instruction pointer `rip` (`16`).
pub ghost const X64_RIP: Reg = 16;
/// RFLAGS Carry flag `CF` (`17`).
pub ghost const X64_CF: Reg = 17;
/// RFLAGS Zero flag `ZF` (`18`).
pub ghost const X64_ZF: Reg = 18;
/// RFLAGS Sign flag `SF` (`19`).
pub ghost const X64_SF: Reg = 19;
/// RFLAGS Overflow flag `OF` (`20`).
pub ghost const X64_OF: Reg = 20;
/// RFLAGS Parity flag `PF` (`21`).
pub ghost const X64_PF: Reg = 21;
/// 64-bit Time-Stamp Counter register `TSC` (`22`, read by `rdtsc`).
pub ghost const X64_TSC: Reg = 22;
/// Reads the 64-bit `TSC` counter from machine state `s`.
pub open(pub) ghost fn rdtsc(s: &State) -> (t: u64) ensures (t as Nat) == word_nat(reg_get(&s.regs, X64_TSC)) { u64::narrow(word_nat(reg_get(&s.regs, X64_TSC))) }
/// 64-bit `lzcnt` count-leading-zeros value semantics.
pub open(pub) ghost fn k_clz(x: u64) -> (n: u64) ensures (n as Nat) == word_nat(w_clz(Size::B64, word_u64(x))) { u64::narrow(word_nat(w_clz(Size::B64, word_u64(x)))) }
/// 64-bit `tzcnt` count-trailing-zeros value semantics.
pub open(pub) ghost fn k_ctz(x: u64) -> (n: u64) ensures (n as Nat) == word_nat(w_ctz(Size::B64, word_u64(x))) { u64::narrow(word_nat(w_ctz(Size::B64, word_u64(x)))) }
/// 64-bit `popcnt` population-count value semantics.
pub open(pub) ghost fn k_popcnt(x: u64) -> (n: u64) ensures (n as Nat) == word_nat(w_popcnt(Size::B64, word_u64(x))) { u64::narrow(word_nat(w_popcnt(Size::B64, word_u64(x)))) }
/// 64-bit `bswap` byte-reverse value semantics.
pub open(pub) ghost fn k_bswap(x: u64) -> (r: u64) ensures (r as Nat) == word_nat(w_bswap(Size::B64, word_u64(x))) { u64::narrow(word_nat(w_bswap(Size::B64, word_u64(x)))) }
/// Castagnoli `crc32` value semantics folding `sz` low bytes of `data` into `crc`.
pub open(pub) ghost fn k_crc32c(crc: u32, data: u64, sz: Size) -> (r: u32) ensures (r as Nat) == word_nat(w_crc32(CRC32C_POLY, sz, word(crc as Nat), word_u64(data))) { u32::narrow(word_nat(w_crc32(CRC32C_POLY, sz, word(crc as Nat), word_u64(data)))) }
/// System V AMD64 calling, frame, trap, and Linux `syscall` convention (`Isa::conv`).
pub open(pub) ghost fn conv() -> (c: Conv) ensures c.pc_reg == X64_RIP && c.sp_reg == X64_RSP && c.sp_align == 16 && c.call_pushes_ret && c.macos_syscall.is_none() {
    Conv {
        pc_reg: X64_RIP, sp_reg: X64_RSP, fp_reg: X64_RBP, link_reg: None, arg_regs: Seq::from([X64_RDI, X64_RSI, X64_RDX, X64_RCX, X64_R8, X64_R9]), ret_regs: Seq::from([X64_RAX, X64_RDX]),
        indirect_ret_reg: Some(X64_RDI), abort_code_reg: X64_RDI, probe_scratch_reg: X64_R11, callee_saved: Seq::from([X64_RBX, X64_RBP, X64_R12, X64_R13, X64_R14, X64_R15]),
        sp_align: 16, red_zone: 128, call_pushes_ret: true,
        linux_syscall: Some(SyscallConv { sysno_reg: X64_RAX, arg_regs: Seq::from([X64_RDI, X64_RSI, X64_RDX, X64_R10, X64_R8, X64_R9]), ret_reg: X64_RAX, clobbered_regs: Seq::from([X64_RCX, X64_R11]) }), macos_syscall: None,
    }
}
