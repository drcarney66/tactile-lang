//! Foreign C import convention predicate, footprint framing, declared stack bounds, and token freshness (`tcb/spec/abi/import.tl`).

use crate::spec::abi::aapcs64::{A64_SP, A64_X8, Aapcs64RetLoc, AbiRegs, aapcs64_callee_saved_ok, aapcs64_classify_ret, aapcs64_entry_ok, aapcs64_return_ok};
use crate::spec::abi::layout_wf::{LayoutId, LayoutTable, layout_get, wf_layout};
use crate::spec::abi::repr::{AbiVal, MemView};
use crate::spec::abi::sysv::{SysvRetLoc, X64_RDI, X64_RSP, sysv_callee_saved_ok, sysv_classify_ret, sysv_entry_ok, sysv_return_ok};
use crate::spec::obj::image::{ObjArch, ObjOs, SymId, ranges_disjoint};

/// Half-open byte address range `[base, base + len)` in the 64-bit virtual address space.
pub ghost struct MemRange { pub base: u64, pub len: u64 }
/// Declared writable memory footprint of a foreign call or exported function.
pub ghost type Footprint = Seq<MemRange>;
/// Whether byte address `addr` falls inside one of the ranges of `fp`.
pub open(pub) ghost fn in_footprint(fp: Footprint, addr: u64) -> (hit: bool) ensures (fp.len() == 0) ==> !hit { exists i in 0..fp.len() { (fp[i].base as Nat) <= (addr as Nat) && (addr as Nat) < (fp[i].base as Nat) + (fp[i].len as Nat) } }
/// Exact token-freshness check: `tok` is non-empty, non-wrapping, and disjoint from live tokens, image, and stack.
pub open(pub) ghost fn fresh_token_range(tok: MemRange, live: Seq<MemRange>, img_segs: Seq<MemRange>, stack_region: MemRange) -> (ok: bool) ensures ok ==> (tok.len > 0u64 && (tok.base as Nat) + (tok.len as Nat) <= (u64::MAX as Nat) + 1) {
    tok.len > 0u64 && (tok.base as Nat) + (tok.len as Nat) <= (u64::MAX as Nat) + 1 && ranges_disjoint(tok.base as Nat, tok.len as Nat, stack_region.base as Nat, stack_region.len as Nat) && (forall i in 0..live.len() { ranges_disjoint(tok.base as Nat, tok.len as Nat, live[i].base as Nat, live[i].len as Nat) }) && (forall j in 0..img_segs.len() { ranges_disjoint(tok.base as Nat, tok.len as Nat, img_segs[j].base as Nat, img_segs[j].len as Nat) })
}
/// Target-dispatched C-ABI entry predicate (`AAPCS64` on A64, `SysV` on x86-64).
pub open(pub) ghost fn c_entry_ok(arch: ObjArch, os: ObjOs, table: &LayoutTable, param_tys: Seq<LayoutId>, ret_ty: LayoutId, args: Seq<AbiVal>, regs: AbiRegs, mem: MemView) -> Prop { match arch { ObjArch::A64 => aapcs64_entry_ok(os, table, param_tys, args, regs, mem), ObjArch::X64 => sysv_entry_ok(table, param_tys, ret_ty, args, regs, mem) } }
/// Target-dispatched C-ABI return + callee-saved preservation predicate (`AAPCS64` on A64, `SysV` on x86-64).
pub open(pub) ghost fn c_return_ok(arch: ObjArch, os: ObjOs, table: &LayoutTable, ret_ty: LayoutId, ret_val: &AbiVal, pre_regs: AbiRegs, pre_mem: MemView, post_regs: AbiRegs, post_mem: MemView) -> Prop {
    match arch { ObjArch::A64 => aapcs64_return_ok(table, ret_ty, ret_val, pre_regs(A64_X8), post_regs, post_mem) && aapcs64_callee_saved_ok(os, pre_regs, post_regs), ObjArch::X64 => sysv_return_ok(table, ret_ty, ret_val, pre_regs(X64_RDI), post_regs, post_mem) && sysv_callee_saved_ok(pre_regs, pre_mem, post_regs) }
}
/// Complete specification of one `#[ffi("..")]` foreign import.
pub ghost struct ImportContract { pub sym: SymId, pub name: Seq<u8>, pub param_tys: Seq<LayoutId>, pub ret_ty: LayoutId, pub stack_bound: Nat, pub returns_token: bool, pub footprint_of: ghost fn(Seq<AbiVal>) -> Footprint, pub req: ghost fn(Seq<AbiVal>, MemView) -> Prop, pub ens: ghost fn(Seq<AbiVal>, MemView, AbiVal, MemView) -> Prop, pub g_e: ghost fn(Seq<AbiVal>, MemView) -> (AbiVal, MemView), pub freshness: Option<ghost fn(AbiVal) -> Option<MemRange>> }
/// Well-formedness of an `ImportContract`: valid types, mandatory freshness, and witness soundness (`req ==> ens(g_e)`).
pub open(pub) ghost fn wf_import_contract(table: &LayoutTable, c: &ImportContract) -> Prop {
    wf_layout(table) && layout_get(table, c.ret_ty).is_some() && (forall i in 0..c.param_tys.len() { layout_get(table, c.param_tys[i]).is_some() }) && (!c.returns_token || c.freshness.is_some()) && forall args: Seq<AbiVal>, mem: MemView { args.len() == c.param_tys.len() && (c.req)(args, mem) ==> { let (rv, pm) = (c.g_e)(args, mem); (c.ens)(args, mem, rv, pm) } }
}
/// Hidden indirect-return (`sret`) buffer range when `ret_ty` exceeds 16 bytes, empty otherwise.
pub open(pub) ghost fn indirect_ret_footprint(arch: ObjArch, table: &LayoutTable, ret_ty: LayoutId, pre_regs: AbiRegs) -> (fp: Footprint) requires layout_get(table, ret_ty).is_some() ensures fp.len() <= 1 {
    let Some(e) = layout_get(table, ret_ty) else { return Seq::empty(); };
    match arch { ObjArch::A64 => match aapcs64_classify_ret(table, ret_ty) { Aapcs64RetLoc::IndirectX8 => Seq::from([MemRange { base: pre_regs(A64_X8), len: e.size }]), _ => Seq::empty() }, ObjArch::X64 => match sysv_classify_ret(table, ret_ty) { SysvRetLoc::IndirectRdi => Seq::from([MemRange { base: pre_regs(X64_RDI), len: e.size }]), _ => Seq::empty() } }
}
/// Lifts a foreign `ImportContract` to one machine-level transition.
pub open(pub) ghost fn import_step_satisfies(arch: ObjArch, os: ObjOs, table: &LayoutTable, c: &ImportContract, pre_regs: AbiRegs, pre_mem: MemView, post_regs: AbiRegs, post_mem: MemView, live_tokens: Seq<MemRange>, img_segs: Seq<MemRange>, stack_region: MemRange, stack_lo: u64) -> Prop {
    wf_import_contract(table, c) && exists args: Seq<AbiVal>, ret_val: AbiVal {
        let (entry_sp, fp) = (match arch { ObjArch::A64 => pre_regs(A64_SP), ObjArch::X64 => pre_regs(X64_RSP) }, (c.footprint_of)(args) ++ indirect_ret_footprint(arch, table, c.ret_ty, pre_regs));
        let frame_lo = (entry_sp as Int) - (c.stack_bound as Int);
        let mem_framed = forall addr: u64 { (!(frame_lo <= (addr as Int) && (addr as Int) < (entry_sp as Int)) && !in_footprint(fp, addr)) ==> post_mem(addr) == pre_mem(addr) };
        let fresh_ok = !c.returns_token || match c.freshness { None => false, Some(get_tok) => match get_tok(ret_val) { None => true, Some(tok) => fresh_token_range(tok, live_tokens, img_segs, stack_region) } };
        c_entry_ok(arch, os, table, c.param_tys, c.ret_ty, args, pre_regs, pre_mem) && (frame_lo >= (stack_lo as Int)) && (c.req)(args, pre_mem) && c_return_ok(arch, os, table, c.ret_ty, &ret_val, pre_regs, pre_mem, post_regs, post_mem) && (c.ens)(args, pre_mem, ret_val, post_mem) && mem_framed && fresh_ok
    }
}
/// Any token-returning foreign import lacking a `freshness` clause is rejected.
pub law token_import_without_freshness_rejected(table: LayoutTable, c: ImportContract) requires c.returns_token && c.freshness.is_none() ensures !wf_import_contract(&table, &c) by crush([wf_import_contract]);
