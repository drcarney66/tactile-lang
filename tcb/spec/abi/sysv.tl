//! x86-64 System V AMD64 ABI (`SysV`) exported & foreign C convention predicate (`tcb/spec/abi/sysv.tl`).

use crate::spec::abi::aapcs64::AbiRegs;
use crate::spec::abi::layout_wf::{LayoutId, LayoutTable, TypeLayout, align_up_nat, layout_get, wf_layout};
use crate::spec::abi::repr::{AbiVal, MemView, Repr, read_mem_slice, repr_in_mem};
pub use crate::spec::isa::x64::conv::{X64_R8, X64_R9, X64_R10, X64_R11, X64_R12, X64_RAX, X64_RBP, X64_RBX, X64_RCX, X64_RDI, X64_RDX, X64_RIP, X64_RSI, X64_RSP};
use crate::spec::obj::reloc::{encode_u64_le, read_u64_le};

/// Maps SysV integer argument ordinal `0..6` to its architectural register (`rdi, rsi, rdx, rcx, r8, r9`).
pub open(pub) ghost fn sysv_arg_reg(ord: Nat) -> (reg: Nat) requires ord < 6 ensures reg < 10 { if ord == 0 { X64_RDI } else if ord == 1 { X64_RSI } else if ord == 2 { X64_RDX } else if ord == 3 { X64_RCX } else if ord == 4 { X64_R8 } else { X64_R9 } }
/// Where SysV places one argument (`Stack` offsets are relative to `entry_rsp + 8`).
pub ghost enum SysvArgLoc { Zst, Reg { reg: Nat, size: u64 }, RegPair { lo_reg: Nat, hi_reg: Nat, size: u64 }, Stack { arg_area_off: Nat, size: u64 } }
/// Where SysV places the return value (`> 16`-byte `MEMORY` class takes hidden sret pointer in `rdi`).
pub enum SysvRetLoc { Void, RegRax(u64), RegRaxRdx(u64), IndirectRdi }
impl Eq for SysvRetLoc { open(pub) fn eq(&self, o: &SysvRetLoc) -> bool { match (self, o) { (SysvRetLoc::Void, SysvRetLoc::Void) | (SysvRetLoc::IndirectRdi, SysvRetLoc::IndirectRdi) => true, (SysvRetLoc::RegRax(a), SysvRetLoc::RegRax(b)) | (SysvRetLoc::RegRaxRdx(a), SysvRetLoc::RegRaxRdx(b)) => *a == *b, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Classifies return type `ret_ty` under integer-only SysV (`0` -> `Void`, `1..=8` -> `rax`, `9..=16` -> `rax:rdx`, `> 16` -> `*rdi`).
pub open(pub) ghost fn sysv_classify_ret(table: &LayoutTable, ret_ty: LayoutId) -> (loc: SysvRetLoc) requires layout_get(table, ret_ty).is_some() ensures (match layout_get(table, ret_ty) { Some(e) => e.size > 16u64 ==> loc == SysvRetLoc::IndirectRdi, None => true }) {
    match layout_get(table, ret_ty) { None => SysvRetLoc::Void, Some(e) => if e.size == 0u64 { SysvRetLoc::Void } else if e.size <= 8u64 { SysvRetLoc::RegRax(e.size) } else if e.size <= 16u64 { SysvRetLoc::RegRaxRdx(e.size) } else { SysvRetLoc::IndirectRdi } }
}
/// Classifies `params[idx..]` starting from GP argument slot `reg_ix` (`1` when `IndirectRdi` consumes `rdi`).
pub open(pub) ghost fn sysv_classify_args(table: &LayoutTable, params: Seq<LayoutId>, idx: Nat, reg_ix: Nat, stack_off: Nat) -> (locs: Seq<SysvArgLoc>) requires idx <= params.len() && reg_ix <= 6 && forall k in idx..params.len() { layout_get(table, params[k]).is_some() } ensures locs.len() == params.len() - idx decreases params.len() - idx {
    if idx == params.len() { return Seq::empty(); }
    let Some(e) = layout_get(table, params[idx]) else { return Seq::filled((params.len() - idx) as Nat, SysvArgLoc::Zst); };
    let slot_align: Nat = if e.align > 8u64 { e.align as Nat } else { 8 };
    let (loc, next_reg, next_stk) = if e.size == 0u64 { (SysvArgLoc::Zst, reg_ix, stack_off) }
        else if e.size <= 8u64 { if reg_ix < 6 { (SysvArgLoc::Reg { reg: sysv_arg_reg(reg_ix), size: e.size }, reg_ix + 1, stack_off) } else { let off = align_up_nat(stack_off, slot_align); (SysvArgLoc::Stack { arg_area_off: off, size: e.size }, 6, off + 8) } }
        else if e.size <= 16u64 { if reg_ix + 2 <= 6 { (SysvArgLoc::RegPair { lo_reg: sysv_arg_reg(reg_ix), hi_reg: sysv_arg_reg(reg_ix + 1), size: e.size }, reg_ix + 2, stack_off) } else { let off = align_up_nat(stack_off, slot_align); (SysvArgLoc::Stack { arg_area_off: off, size: e.size }, 6, off + 16) } }
        else { let off = align_up_nat(stack_off, slot_align); (SysvArgLoc::Stack { arg_area_off: off, size: e.size }, reg_ix, off + align_up_nat(e.size as Nat, 8)) };
    Seq::from([loc]) ++ sysv_classify_args(table, params, idx + 1, next_reg, next_stk)
}
/// Checks whether argument `val` of type `ty` is placed at `loc` in `(regs, mem)` at `entry_rsp`.
pub open(pub) ghost fn sysv_arg_at(table: &LayoutTable, ty: LayoutId, val: &AbiVal, loc: SysvArgLoc, regs: AbiRegs, mem: MemView, entry_rsp: u64) -> Prop {
    match loc {
        SysvArgLoc::Zst => Repr(table, ty, val, Seq::empty(), mem),
        SysvArgLoc::Reg { reg, size } => (size as Nat) <= 8 && Repr(table, ty, val, encode_u64_le(regs(reg))[..size as Nat], mem),
        SysvArgLoc::RegPair { lo_reg, hi_reg, size } => 8 < (size as Nat) && (size as Nat) <= 16 && Repr(table, ty, val, (encode_u64_le(regs(lo_reg)) ++ encode_u64_le(regs(hi_reg)))[..size as Nat], mem),
        SysvArgLoc::Stack { arg_area_off, size } => { let a = (entry_rsp as Nat) + 8 + arg_area_off; a <= (u64::MAX as Nat) && a + (size as Nat) <= (u64::MAX as Nat) + 1 && match read_mem_slice(mem, u64::narrow(a), size as Nat) { Some(bs) => Repr(table, ty, val, bs, mem), None => false } }
    }
}
/// Full SysV entry convention predicate: `(rsp & 15) == 8`, mapped 8-byte return address at `[rsp]`, and arguments placed.
pub open(pub) ghost fn sysv_entry_ok(table: &LayoutTable, param_tys: Seq<LayoutId>, ret_ty: LayoutId, args: Seq<AbiVal>, regs: AbiRegs, mem: MemView) -> Prop {
    wf_layout(table) && param_tys.len() == args.len() && ((regs(X64_RSP) & 15u64) == 8u64) && layout_get(table, ret_ty).is_some() && read_mem_slice(mem, regs(X64_RSP), 8).is_some() && (forall k in 0..param_tys.len() { layout_get(table, param_tys[k]).is_some() }) && { let locs = sysv_classify_args(table, param_tys, 0, match sysv_classify_ret(table, ret_ty) { SysvRetLoc::IndirectRdi => 1, _ => 0 }, 0); forall i: Nat { i < args.len() ==> sysv_arg_at(table, param_tys[i], &args[i], locs[i], regs, mem, regs(X64_RSP)) } }
}
/// Full SysV return convention predicate (`rax`, `rax:rdx`, or indirect sret buffer at `entry_rdi` echoed in `rax`).
pub open(pub) ghost fn sysv_return_ok(table: &LayoutTable, ret_ty: LayoutId, ret_val: &AbiVal, entry_rdi: u64, post_regs: AbiRegs, post_mem: MemView) -> Prop {
    wf_layout(table) && layout_get(table, ret_ty).is_some() && match sysv_classify_ret(table, ret_ty) { SysvRetLoc::Void => Repr(table, ret_ty, ret_val, Seq::empty(), post_mem), SysvRetLoc::RegRax(sz) => (sz as Nat) <= 8 && Repr(table, ret_ty, ret_val, encode_u64_le(post_regs(X64_RAX))[..sz as Nat], post_mem), SysvRetLoc::RegRaxRdx(sz) => 8 < (sz as Nat) && (sz as Nat) <= 16 && Repr(table, ret_ty, ret_val, (encode_u64_le(post_regs(X64_RAX)) ++ encode_u64_le(post_regs(X64_RDX)))[..sz as Nat], post_mem), SysvRetLoc::IndirectRdi => post_regs(X64_RAX) == entry_rdi && repr_in_mem(table, ret_ty, ret_val, entry_rdi, post_mem) }
}
/// SysV callee-saved preservation (`rbx`, `rbp`, `r12..=r15`, `rsp == entry_rsp + 8`, `rip == *[entry_rsp]`).
pub open(pub) ghost fn sysv_callee_saved_ok(pre_regs: AbiRegs, pre_mem: MemView, post_regs: AbiRegs) -> (ok: bool) ensures ok ==> (post_regs(X64_RBX) == pre_regs(X64_RBX) && post_regs(X64_RBP) == pre_regs(X64_RBP)) {
    let entry_rsp = pre_regs(X64_RSP);
    (entry_rsp as Nat) + 8 <= (u64::MAX as Nat) && (post_regs(X64_RSP) as Nat) == (entry_rsp as Nat) + 8 && post_regs(X64_RBX) == pre_regs(X64_RBX) && post_regs(X64_RBP) == pre_regs(X64_RBP) && (forall r in 12..16 { post_regs(r) == pre_regs(r) }) && match read_mem_slice(pre_mem, entry_rsp, 8) { Some(rbs) => read_u64_le(rbs, 0) == Some(post_regs(X64_RIP)), None => false }
}
/// Two-word (16-byte) aggregates return in `rax:rdx` under SysV.
pub law sysv_two_word_returns_in_rax_rdx(table: LayoutTable, ret_ty: LayoutId, e: TypeLayout) requires layout_get(&table, ret_ty) == Some(e) && e.size == 16u64 ensures sysv_classify_ret(&table, ret_ty) == SysvRetLoc::RegRaxRdx(16u64) by crush([sysv_classify_ret]);
