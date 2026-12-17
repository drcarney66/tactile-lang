//! Arm64 Procedure Call Standard (`AAPCS64`) exported & foreign C convention predicate (`tcb/spec/abi/aapcs64.tl`).

use crate::spec::abi::layout_wf::{LayoutId, LayoutTable, TypeLayout, align_up_nat, layout_get, wf_layout};
use crate::spec::abi::repr::{AbiVal, MemView, Repr, read_mem_slice, repr_in_mem};
pub use crate::spec::isa::a64::conv::{A64_FP, A64_LR, A64_PC, A64_SP, A64_X0, A64_X1, A64_X8, A64_X18};
use crate::spec::obj::image::ObjOs;
use crate::spec::obj::reloc::encode_u64_le;

/// Register file snapshot mapping register index `Nat` to its 64-bit value.
pub ghost type AbiRegs = ghost fn(Nat) -> u64;
/// Where AAPCS64 places one argument at function entry.
pub ghost enum Aapcs64ArgLoc { Zst, Reg { reg: Nat, size: u64 }, RegPair { lo_reg: Nat, hi_reg: Nat, size: u64 }, IndirectReg { ptr_reg: Nat }, Stack { sp_off: Nat, size: u64 }, IndirectStack { ptr_sp_off: Nat } }
/// Where AAPCS64 places the return value (`> 16` bytes use caller-supplied buffer in `x8`).
pub enum Aapcs64RetLoc { Void, RegX0(u64), RegX0X1(u64), IndirectX8 }
impl Eq for Aapcs64RetLoc { open(pub) fn eq(&self, o: &Aapcs64RetLoc) -> bool { match (self, o) { (Aapcs64RetLoc::Void, Aapcs64RetLoc::Void) | (Aapcs64RetLoc::IndirectX8, Aapcs64RetLoc::IndirectX8) => true, (Aapcs64RetLoc::RegX0(a), Aapcs64RetLoc::RegX0(b)) | (Aapcs64RetLoc::RegX0X1(a), Aapcs64RetLoc::RegX0X1(b)) => *a == *b, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Classifies return type `ret_ty` under AAPCS64 (`0` -> `Void`, `1..=8` -> `x0`, `9..=16` -> `x0:x1`, `> 16` -> `*x8`).
pub open(pub) ghost fn aapcs64_classify_ret(table: &LayoutTable, ret_ty: LayoutId) -> (loc: Aapcs64RetLoc) requires layout_get(table, ret_ty).is_some() ensures (match layout_get(table, ret_ty) { Some(e) => e.size > 16u64 ==> loc == Aapcs64RetLoc::IndirectX8, None => true }) {
    match layout_get(table, ret_ty) { None => Aapcs64RetLoc::Void, Some(e) => if e.size == 0u64 { Aapcs64RetLoc::Void } else if e.size <= 8u64 { Aapcs64RetLoc::RegX0(e.size) } else if e.size <= 16u64 { Aapcs64RetLoc::RegX0X1(e.size) } else { Aapcs64RetLoc::IndirectX8 } }
}
/// Classifies `params[idx..]` under AAPCS64 (`ngrn` in `0..=8`, `nsaa` stack byte offset).
pub open(pub) ghost fn aapcs64_classify_args(os: ObjOs, table: &LayoutTable, params: Seq<LayoutId>, idx: Nat, ngrn: Nat, nsaa: Nat) -> (locs: Seq<Aapcs64ArgLoc>) requires idx <= params.len() && forall k in idx..params.len() { layout_get(table, params[k]).is_some() } ensures locs.len() == params.len() - idx decreases params.len() - idx {
    if idx == params.len() { return Seq::empty(); }
    let Some(e) = layout_get(table, params[idx]) else { return Seq::filled((params.len() - idx) as Nat, Aapcs64ArgLoc::Zst); };
    let slot_align: Nat = if os == ObjOs::MacOs { if e.align == 0u64 { 1 } else { e.align as Nat } } else if e.align > 8u64 { e.align as Nat } else { 8 };
    let (loc, next_ngrn, next_nsaa) = if e.size == 0u64 { (Aapcs64ArgLoc::Zst, ngrn, nsaa) }
        else if e.size > 16u64 { if ngrn < 8 { (Aapcs64ArgLoc::IndirectReg { ptr_reg: ngrn }, ngrn + 1, nsaa) } else { let off = align_up_nat(nsaa, 8); (Aapcs64ArgLoc::IndirectStack { ptr_sp_off: off }, 8, off + 8) } }
        else if e.size <= 8u64 { if ngrn < 8 { (Aapcs64ArgLoc::Reg { reg: ngrn, size: e.size }, ngrn + 1, nsaa) } else { let off = align_up_nat(nsaa, slot_align); (Aapcs64ArgLoc::Stack { sp_off: off, size: e.size }, 8, off + (if os == ObjOs::MacOs { e.size as Nat } else { 8 })) } }
        else { let areg = if os != ObjOs::MacOs && e.align == 16u64 && ((ngrn % 2) == 1) { ngrn + 1 } else { ngrn }; if areg + 2 <= 8 { (Aapcs64ArgLoc::RegPair { lo_reg: areg, hi_reg: areg + 1, size: e.size }, areg + 2, nsaa) } else { let off = align_up_nat(nsaa, if slot_align < 8 { 8 } else { slot_align }); (Aapcs64ArgLoc::Stack { sp_off: off, size: e.size }, 8, off + 16) } };
    Seq::from([loc]) ++ aapcs64_classify_args(os, table, params, idx + 1, next_ngrn, next_nsaa)
}
/// Checks whether argument `val` of type `ty` is placed at `loc` in `(regs, mem)` at entry `sp`.
pub open(pub) ghost fn aapcs64_arg_at(table: &LayoutTable, ty: LayoutId, val: &AbiVal, loc: Aapcs64ArgLoc, regs: AbiRegs, mem: MemView, sp: u64) -> Prop {
    match loc {
        Aapcs64ArgLoc::Zst => Repr(table, ty, val, Seq::empty(), mem),
        Aapcs64ArgLoc::Reg { reg, size } => (size as Nat) <= 8 && Repr(table, ty, val, encode_u64_le(regs(reg))[..size as Nat], mem),
        Aapcs64ArgLoc::RegPair { lo_reg, hi_reg, size } => 8 < (size as Nat) && (size as Nat) <= 16 && Repr(table, ty, val, (encode_u64_le(regs(lo_reg)) ++ encode_u64_le(regs(hi_reg)))[..size as Nat], mem),
        Aapcs64ArgLoc::IndirectReg { ptr_reg } => repr_in_mem(table, ty, val, regs(ptr_reg), mem),
        Aapcs64ArgLoc::Stack { sp_off, size } => (sp as Nat) + sp_off <= (u64::MAX as Nat) && (sp as Nat) + sp_off + (size as Nat) <= (u64::MAX as Nat) + 1 && match read_mem_slice(mem, u64::narrow((sp as Nat) + sp_off), size as Nat) { Some(bs) => Repr(table, ty, val, bs, mem), None => false },
        Aapcs64ArgLoc::IndirectStack { ptr_sp_off } => (sp as Nat) + ptr_sp_off + 8 <= (u64::MAX as Nat) + 1 && match read_mem_slice(mem, u64::narrow((sp as Nat) + ptr_sp_off), 8) { Some(pbs) => exists ptr: u64 { encode_u64_le(ptr) == pbs && repr_in_mem(table, ty, val, ptr, mem) }, None => false },
    }
}
/// Full AAPCS64 entry convention predicate: 16-byte aligned `sp`, valid `LayoutTable`, and all arguments placed.
pub open(pub) ghost fn aapcs64_entry_ok(os: ObjOs, table: &LayoutTable, param_tys: Seq<LayoutId>, args: Seq<AbiVal>, regs: AbiRegs, mem: MemView) -> Prop {
    wf_layout(table) && param_tys.len() == args.len() && ((regs(A64_SP) & 15u64) == 0u64) && (forall k in 0..param_tys.len() { layout_get(table, param_tys[k]).is_some() }) && { let locs = aapcs64_classify_args(os, table, param_tys, 0, 0, 0); forall i: Nat { i < args.len() ==> aapcs64_arg_at(table, param_tys[i], &args[i], locs[i], regs, mem, regs(A64_SP)) } }
}
/// Full AAPCS64 return convention predicate (`x0`, `x0:x1`, or indirect buffer at entry `x8`).
pub open(pub) ghost fn aapcs64_return_ok(table: &LayoutTable, ret_ty: LayoutId, ret_val: &AbiVal, entry_x8: u64, post_regs: AbiRegs, post_mem: MemView) -> Prop {
    wf_layout(table) && layout_get(table, ret_ty).is_some() && match aapcs64_classify_ret(table, ret_ty) { Aapcs64RetLoc::Void => Repr(table, ret_ty, ret_val, Seq::empty(), post_mem), Aapcs64RetLoc::RegX0(sz) => (sz as Nat) <= 8 && Repr(table, ret_ty, ret_val, encode_u64_le(post_regs(A64_X0))[..sz as Nat], post_mem), Aapcs64RetLoc::RegX0X1(sz) => 8 < (sz as Nat) && (sz as Nat) <= 16 && Repr(table, ret_ty, ret_val, (encode_u64_le(post_regs(A64_X0)) ++ encode_u64_le(post_regs(A64_X1)))[..sz as Nat], post_mem), Aapcs64RetLoc::IndirectX8 => repr_in_mem(table, ret_ty, ret_val, entry_x8, post_mem) }
}
/// AAPCS64 callee-saved preservation (`x19..=x29`, `sp`, return to `entry_lr`, plus `x18` on Darwin).
pub open(pub) ghost fn aapcs64_callee_saved_ok(os: ObjOs, pre_regs: AbiRegs, post_regs: AbiRegs) -> (ok: bool) ensures ok ==> (post_regs(A64_SP) == pre_regs(A64_SP) && post_regs(A64_PC) == pre_regs(A64_LR)) { post_regs(A64_SP) == pre_regs(A64_SP) && post_regs(A64_PC) == pre_regs(A64_LR) && (os != ObjOs::MacOs || post_regs(A64_X18) == pre_regs(A64_X18)) && forall r in 19..30 { post_regs(r) == pre_regs(r) } }
/// Two-word (16-byte) aggregates return in `x0:x1` rather than indirectly.
pub law aapcs64_two_word_returns_in_x0_x1(table: LayoutTable, ret_ty: LayoutId, e: TypeLayout) requires layout_get(&table, ret_ty) == Some(e) && e.size == 16u64 ensures aapcs64_classify_ret(&table, ret_ty) == Aapcs64RetLoc::RegX0X1(16u64) by crush([aapcs64_classify_ret]);
