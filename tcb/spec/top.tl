//! Top-level trusted execution model and release theorems (`tcb/spec/top.tl`).

use crate::spec::abi::aapcs64::{A64_LR, A64_PC, A64_SP, A64_X0, AbiRegs};
use crate::spec::abi::import::{Footprint, ImportContract, MemRange, c_entry_ok, c_return_ok, import_step_satisfies, in_footprint, wf_import_contract};
use crate::spec::abi::layout_wf::{LayoutId, LayoutTable, align_up_nat, wf_layout};
use crate::spec::abi::repr::{AbiVal, MemView};
use crate::spec::abi::syscall::{SyscallArgs, SyscallKey, decode_linux_syscall_nr, is_syscall_err, pinned_syscall};
use crate::spec::abi::sysv::{X64_RDI, X64_RIP, X64_RSP};
use crate::spec::isa::a64::{conv as a64_conv, decode as a64_decode, lift as a64_lift};
use crate::spec::isa::x64::{conv as x64_conv, decode as x64_decode, lift as x64_lift};
use crate::spec::machine::code::{ExtAns, ExternSym, MachineCfg, SvcAns, TargetOs, WorldOracle, restore_saved, run as run_machine};
use crate::spec::machine::mapped::{AddrRange, Mapped, Perm, map_range, mapped_empty, mapped_wf, perm_at, range_contains};
use crate::spec::machine::state::{ByteMem, MemWrite, RegFile, State, Status, WorldEvent, mem_apply_writes, mem_get_byte, mem_read, mem_write, mem_write_slice, mem_zero, reg_get, reg_set, regs_write_many, regs_zero};
pub use crate::spec::machine::state::ExeTrace;
pub use crate::spec::machine::state::Status::*;
use crate::spec::machine::word::{Size, Word, byte_nat, word, word_nat, word_u64};
use crate::spec::obj::image::{EXT_STUB_BASE, Fixup, Image, ObjArch, ObjOs, SegPerm, Segment, SymId, ext_stub_addr, find_symbol, find_symbol_by_vaddr, ranges_disjoint, resolve_extern_pc, sym_id_eq, target_page_size, wf_image};

/// Loader virtual-address slide (`0` on static Linux `ET_EXEC`; page-aligned offset on macOS).
pub ghost struct Slide(pub Nat);
/// Static bound that may be infinite when the call graph recurses (`stack_need`).
pub ghost enum NatInf { Fin(Nat), Inf }
impl Eq for NatInf { open(pub) fn eq(&self, o: &NatInf) -> bool { match (self, o) { (NatInf::Fin(a), NatInf::Fin(b)) => *a == *b, (NatInf::Inf, NatInf::Inf) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for NatInf { open(pub) fn cmp(&self, o: &NatInf) -> Ordering { match (self, o) { (NatInf::Fin(a), NatInf::Fin(b)) => if *a < *b { Ordering::Less } else if *a == *b { Ordering::Equal } else { Ordering::Greater }, (NatInf::Fin(_), NatInf::Inf) => Ordering::Less, (NatInf::Inf, NatInf::Fin(_)) => Ordering::Greater, (NatInf::Inf, NatInf::Inf) => Ordering::Equal } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
/// Terminal observation of a finished executable run.
pub ghost enum ExeOutcome { Exit(u8), Trap(Word, u16, Word) }
/// Bundle of foreign import contracts and checked ABI layouts assumed by `exe_satisfies`.
pub ghost struct Contracts { pub imports: Seq<ImportContract>, pub layouts: LayoutTable, pub allows_threads: bool }
/// Sentinel synthetic symbol ID (`u32::MAX`) used by the macOS dyld C-entry return trampoline.
pub const DYLD_RETURN_SYM_RAW: u32 = 0xffff_ffffu32;
/// Virtual address of the 16-byte `Perm::RX` dyld exit trampoline mapped on macOS loads.
pub const DYLD_RETURN_STUB_ADDR: u64 = 0x7fff_fff0_0000u64;
/// Projects `State.regs` into `u64`-valued `AbiRegs`.
pub open(pub) ghost fn state_abi_regs(rf: &RegFile) -> (out: AbiRegs) ensures forall r: Nat { out(r) == u64::narrow(word_nat(reg_get(rf, r))) } { let rcopy = *rf; move |r: Nat| -> u64 { u64::narrow(word_nat(reg_get(&rcopy, r))) } }
/// Projects `(State.mem, State.mapped)` into partial readable `MemView`.
pub open(pub) ghost fn state_mem_view(mem: &ByteMem, mapped: &Mapped) -> (out: MemView) ensures forall a: u64 { (perm_at(mapped, a as Nat) == Perm::Unmapped) ==> out(a).is_none() } { let (mc, pc) = (*mem, *mapped); move |addr: u64| -> Option<u8> { match perm_at(&pc, addr as Nat) { Perm::Unmapped => None, _ => Some(u8::narrow(byte_nat(mem_get_byte(&mc, addr as Nat)))) } } }
/// Removes allocations starting at `ubase` from `live` on `munmap`.
pub open(pub) ghost fn filter_out_base(live: Seq<MemRange>, ubase: u64, idx: Nat) -> (out: Seq<MemRange>) requires idx <= live.len() ensures out.len() <= live.len() - idx decreases live.len() - idx { if idx == live.len() { Seq::empty() } else if live[idx].base == ubase { filter_out_base(live, ubase, idx + 1) } else { Seq::from([live[idx]]) ++ filter_out_base(live, ubase, idx + 1) } }
/// Collects live `mmap`-minted token regions across trace prefix `evs[..idx]`.
pub open(pub) ghost fn active_tokens_of_trace(arch: ObjArch, evs: ExeTrace, idx: Nat) -> (live: Seq<MemRange>) requires idx <= evs.len() ensures (idx == 0) ==> live.len() == 0 decreases idx {
    if idx == 0 { return Seq::empty(); }
    let prev = active_tokens_of_trace(arch, evs, (idx - 1) as Nat);
    match evs[(idx - 1) as Nat] { WorldEvent::Svc { sysno, args, ret, .. } => match decode_linux_syscall_nr(arch, u64::narrow(word_nat(sysno))) {
        Some(SyscallKey::Mmap) => { let rv = u64::narrow(word_nat(ret)); if !is_syscall_err(rv) && args.len() >= 2 { let mlen = align_up_nat(word_nat(args[1]), 4096); if mlen <= (u64::MAX as Nat) { prev.push(MemRange { base: rv, len: u64::narrow(mlen) }) } else { prev } } else { prev } }
        Some(SyscallKey::Munmap) => if word_nat(ret) == 0 && args.len() >= 2 { filter_out_base(prev, u64::narrow(word_nat(args[0])), 0) } else { prev }, _ => prev,
    }, _ => prev }
}
/// Looks up foreign contract `sym_raw` in `imports`.
pub open(pub) ghost fn find_import_contract(imports: Seq<ImportContract>, sym_raw: u32, idx: Nat) -> (res: Option<ImportContract>) requires idx <= imports.len() ensures match res { Some(c) => c.sym.0 == sym_raw, None => true } decreases imports.len() - idx { if idx == imports.len() { None } else if imports[idx].sym.0 == sym_raw { Some(imports[idx]) } else { find_import_contract(imports, sym_raw, idx + 1) } }
/// Converts loaded image segments at `slide` into half-open `MemRange`s for token-freshness disjointness.
pub open(pub) ghost fn image_mem_ranges(segs: Seq<Segment>, slide: Slide, idx: Nat) -> (out: Seq<MemRange>)
    requires idx <= segs.len()
    ensures out.len() == segs.len() - idx
    decreases segs.len() - idx
{
    if idx == segs.len() {
        Seq::empty()
    } else {
        let s = segs[idx];
        let r = MemRange { base: u64::narrow(slide.0 + (s.vaddr as Nat)), len: s.mem_size };
        Seq::from([r]) ++ image_mem_ranges(segs, slide, idx + 1)
    }
}
/// Checks whether `w`'s stack + guard fit `img` and are disjoint from every slid image segment.
pub open(pub) ghost fn stack_disjoint_from_image(img: &Image, slide: Slide, w: &ExeWorld) -> (ok: bool)
    ensures ok ==> (img.os != ObjOs::MacOs || w.stack_len >= img.stack_bytes)
{
    let (sbase, slen, glen) = (w.stack_base as Nat, w.stack_len, w.guard_len);
    glen >= 4096 && slen >= 16384 && glen <= sbase && sbase + slen <= (EXT_STUB_BASE as Nat)
        && (img.os != ObjOs::MacOs || slen >= img.stack_bytes)
        && forall i in 0..img.segments.len() {
            ranges_disjoint(
                slide.0 + (img.segments[i].vaddr as Nat),
                img.segments[i].mem_size as Nat,
                (sbase - glen) as Nat,
                glen + slen,
            )
        }
}
/// Host environment and nondeterministic OS/foreign oracle.
pub ghost struct ExeWorld { pub stack_base: u64, pub stack_len: Nat, pub guard_len: Nat, pub argc: u64, pub ext_bounds: ghost fn(u32) -> (Seq<AddrRange>, Nat), pub oracle: WorldOracle }
impl ExeWorld {
    /// Image-parameterized world adherence predicate `w.keeps_for(ext, img_segs)` enforcing `img_segs` token freshness.
    pub open(pub) fn keeps_for(&self, ext: Contracts, img_segs: Seq<MemRange>) -> Prop {
        !ext.allows_threads && wf_layout(&ext.layouts) && self.guard_len >= 4096 && self.stack_len >= 16384 && ((self.stack_base & 0xfffu64) == 0u64) && ((self.stack_len % 4096) == 0) && (self.guard_len <= (self.stack_base as Nat)) && ((self.stack_base as Nat) + self.stack_len <= (EXT_STUB_BASE as Nat))
            && (forall i: Nat { i < ext.imports.len() ==> (wf_import_contract(&ext.layouts, &ext.imports[i]) && ((self.ext_bounds)(ext.imports[i].sym.0)).1 == ext.imports[i].stack_bound) })
            && (forall arch: ObjArch, s: State, sysno: Word, args: Seq<Word> {
                (mapped_wf(&s.mapped) && s.mapped.guard.base + s.mapped.guard.len + s.mapped.stack.len <= (u64::MAX as Nat) && args.len() >= 6) ==> {
                    let sargs = SyscallArgs { a0: u64::narrow(word_nat(args[0])), a1: u64::narrow(word_nat(args[1])), a2: u64::narrow(word_nat(args[2])), a3: u64::narrow(word_nat(args[3])), a4: u64::narrow(word_nat(args[4])), a5: u64::narrow(word_nat(args[5])) };
                    let (pre_mv, live, stk_r) = (state_mem_view(&s.mem, &s.mapped), active_tokens_of_trace(arch, s.trace_log, s.trace_log.len()), MemRange { base: u64::narrow(s.mapped.guard.base), len: u64::narrow(s.mapped.guard.len + s.mapped.stack.len) });
                    match decode_linux_syscall_nr(arch, u64::narrow(word_nat(sysno))) {
                        None => true, Some(SyscallKey::Exit | SyscallKey::ExitGroup) => (self.oracle.on_svc)(s, sysno, args) == SvcAns::Exit(u8::truncate(sargs.a0)),
                        Some(k) => { let pin = pinned_syscall(k); (pin.req)(sargs, pre_mv) ==> match (self.oracle.on_svc)(s, sysno, args) { SvcAns::Return { ret, writes, mapped_after, .. } => (pin.ens)(sargs, pre_mv, u64::narrow(word_nat(ret)), state_mem_view(&mem_apply_writes(s.mem, writes), &mapped_after), live, img_segs, stk_r), _ => false } }
                    }
                }
            })
            && (forall arch: ObjArch, os: ObjOs, s: State, esym: ExternSym, args: Seq<Word>, mbefore: Seq<MemWrite> {
                (mapped_wf(&s.mapped) && s.mapped.guard.base + s.mapped.guard.len + s.mapped.stack.len <= (u64::MAX as Nat)) ==> if esym.sym_id == DYLD_RETURN_SYM_RAW && args.len() >= 1 { (self.oracle.on_ext)(s, esym, args, mbefore) == ExtAns::Exit(u8::truncate(u64::narrow(word_nat(args[0])))) } else {
                    match find_import_contract(ext.imports, esym.sym_id, 0) { None => true, Some(ic) => {
                        let (pre_rf, pre_mv) = (state_abi_regs(&s.regs), state_mem_view(&s.mem, &s.mapped));
                        (exists t_args: Seq<AbiVal> { c_entry_ok(arch, os, &ext.layouts, ic.param_tys, ic.ret_ty, t_args, pre_rf, pre_mv) && (ic.req)(t_args, pre_mv) }) ==> match (self.oracle.on_ext)(s, esym, args, mbefore) {
                            ExtAns::Return { rets, writes, scratch } => {
                                let ws_ok = forall wi in 0..writes.len() { writes[wi].base + writes[wi].bytes.len() <= 2.pow(64) && forall bi in 0..writes[wi].bytes.len() { let a = writes[wi].base + bi; perm_at(&s.mapped, a) == Perm::RW && exists j in 0..esym.footprint.len() { range_contains(esym.footprint[j], a) } } };
                                let conv = if arch == ObjArch::A64 { a64_conv::conv() } else { x64_conv::conv() };
                                let (caller_sp, ret_pc) = if arch == ObjArch::A64 { (reg_get(&s.regs, A64_SP), reg_get(&s.regs, A64_LR)) } else { (word(word_nat(reg_get(&s.regs, X64_RSP)) + 8), mem_read(&s.mem, Size::B64, reg_get(&s.regs, X64_RSP))) };
                                let post_rf = reg_set(reg_set(regs_write_many(restore_saved(scratch, &s.regs, conv.callee_saved), conv.ret_regs, rets), conv.sp_reg, caller_sp), conv.pc_reg, ret_pc);
                                let stk_r = MemRange { base: u64::narrow(s.mapped.guard.base), len: u64::narrow(s.mapped.guard.len + s.mapped.stack.len) };
                                ws_ok && import_step_satisfies(arch, os, &ext.layouts, &ic, pre_rf, pre_mv, state_abi_regs(&post_rf), state_mem_view(&mem_apply_writes(s.mem, writes), &s.mapped), active_tokens_of_trace(arch, s.trace_log, s.trace_log.len()), img_segs, stk_r, u64::narrow(s.mapped.stack.base))
                            }
                            _ => false,
                        }
                    } }
                }
            })
    }
    /// Image-independent world adherence predicate (`ext_satisfiable`).
    pub open(pub) fn keeps(&self, ext: Contracts) -> Prop { self.keeps_for(ext, Seq::empty()) }
}
/// Checks whether `slide` is legal for `img` (`0` on static Linux `ET_EXEC`; page-aligned & non-wrapping on macOS).
pub open(pub) ghost fn slide_valid(img: &Image, slide: Slide) -> (ok: bool) ensures (img.os == ObjOs::Linux && ok) ==> slide.0 == 0 {
    let pg = target_page_size(img.arch, img.os) as Nat;
    if img.os == ObjOs::Linux { slide.0 == 0 } else { ((slide.0 % pg) == 0) && forall i in 0..img.segments.len() { slide.0 + (img.segments[i].vaddr as Nat) + (img.segments[i].mem_size as Nat) <= (EXT_STUB_BASE as Nat) } }
}
/// Maps `segs[idx..]` at `slide` into `(mem, mapped)` with each segment's bytes and permission.
pub open(pub) ghost fn map_image_segments(segs: Seq<Segment>, slide: Nat, idx: Nat, mem: ByteMem, mapped: Mapped) -> (out: (ByteMem, Mapped)) requires idx <= segs.len() ensures (idx == segs.len()) ==> out == (mem, mapped) decreases segs.len() - idx {
    if idx == segs.len() { return (mem, mapped); }
    let s = segs[idx]; let (base, perm) = (slide + (s.vaddr as Nat), match s.perm { SegPerm::RX => Perm::RX, SegPerm::R => Perm::R, SegPerm::RW => Perm::RW });
    map_image_segments(segs, slide, idx + 1, mem_write_slice(mem, base, s.bytes), map_range(mapped, AddrRange { base, len: s.mem_size as Nat }, perm))
}
/// Applies macOS `LC_DYLD_CHAINED_FIXUPS` `[idx..fxs.len())` into `RW`-mapped memory.
pub open(pub) ghost fn apply_macho_fixups(img: &Image, fxs: Seq<Fixup>, slide: Nat, idx: Nat, mem: ByteMem, mapped: &Mapped) -> (res: Option<ByteMem>) requires idx <= fxs.len() ensures (idx == fxs.len()) ==> res == Some(mem) decreases fxs.len() - idx {
    if idx == fxs.len() { return Some(mem); }
    let (slot_va, val_u64) = match fxs[idx] {
        Fixup::Rebase64 { vaddr, target_vaddr, addend } => { let t = slide + (target_vaddr as Nat) + (addend as Nat); if t > (u64::MAX as Nat) { return None; } else { (vaddr, u64::narrow(t)) } }
        Fixup::Bind64 { vaddr, sym, addend } => { let Some(sinfo) = find_symbol(img, sym) else { return None; }; let t: Int = (ext_stub_addr(sym) as Int) + (addend as Int); if sinfo.defined || t < 0 || t > (u64::MAX as Int) { return None; } else { (vaddr, u64::narrow(t)) } }
    };
    let slid_slot = slide + (slot_va as Nat);
    if slid_slot + 8 > (EXT_STUB_BASE as Nat) || !(forall b in 0..8 { perm_at(mapped, slid_slot + b) == Perm::RW }) { None } else { apply_macho_fixups(img, fxs, slide, idx + 1, mem_write(mem, Size::B64, word(slid_slot), word_u64(val_u64)), mapped) }
}
/// Per-target executable loader `load(img, slide, w)`.
pub open(pub) ghost fn load(img: Image, slide: Slide, w: ExeWorld) -> (res: Option<State>) ensures match res { Some(s0) => s0.status == Status::Running && s0.trace_log.len() == 0, None => true } {
    if !wf_image(&img) || !slide_valid(&img, slide) { return None; }
    let (sbase, slen, glen) = (w.stack_base as Nat, w.stack_len, w.guard_len);
    if glen < 4096 || slen < 16384 || glen > sbase || sbase + slen > (EXT_STUB_BASE as Nat) || (img.os == ObjOs::MacOs && slen < img.stack_bytes) { return None; }
    let (guard_r, stack_r) = (AddrRange { base: (sbase - glen) as Nat, len: glen }, AddrRange { base: sbase, len: slen });
    if !(forall i in 0..img.segments.len() { ranges_disjoint(slide.0 + (img.segments[i].vaddr as Nat), img.segments[i].mem_size as Nat, guard_r.base, glen + slen) }) { return None; }
    let (mem1, mapped1) = map_image_segments(img.segments, slide.0, 0, mem_zero(), map_range(mapped_empty(stack_r, guard_r), stack_r, Perm::RW));
    let (entry_pc, sp_top) = (word(slide.0 + (img.entry as Nat)), ((sbase + slen) - 64) as Nat);
    let sp_aligned = (sp_top - (sp_top % 16)) as Nat;
    if img.os == ObjOs::Linux {
        let (pc_r, sp_r) = match img.arch { ObjArch::A64 => (A64_PC, A64_SP), ObjArch::X64 => (X64_RIP, X64_RSP) };
        Some(State { regs: reg_set(reg_set(regs_zero(), sp_r, word(sp_aligned)), pc_r, entry_pc), mem: mem_write(mem1, Size::B64, word(sp_aligned), word_u64(w.argc)), mapped: mapped1, status: Status::Running, trace_log: Seq::empty() })
    } else {
        let Some(mem2) = apply_macho_fixups(&img, img.fixups, slide.0, 0, mem1, &mapped1) else { return None; };
        let stub_bytes = match img.arch { ObjArch::A64 => Seq::from([0x00u8, 0x00u8, 0x00u8, 0x94u8]), ObjArch::X64 => Seq::from([0x48u8, 0x89u8, 0xc7u8, 0xe8u8, 0xf8u8, 0xffu8, 0xffu8, 0xffu8]) };
        let (mem3, mapped2) = (mem_write_slice(mem2, DYLD_RETURN_STUB_ADDR as Nat, stub_bytes), map_range(mapped1, AddrRange { base: DYLD_RETURN_STUB_ADDR as Nat, len: 16 }, Perm::RX));
        let (rf, mem4) = match img.arch {
            ObjArch::A64 => (reg_set(reg_set(reg_set(reg_set(regs_zero(), A64_X0, word_u64(w.argc)), A64_LR, word_u64(DYLD_RETURN_STUB_ADDR)), A64_SP, word(sp_aligned)), A64_PC, entry_pc), mem3),
            ObjArch::X64 => { let c_rsp = (sp_aligned - 8) as Nat; (reg_set(reg_set(reg_set(regs_zero(), X64_RDI, word_u64(w.argc)), X64_RSP, word(c_rsp)), X64_RIP, entry_pc), mem_write(mem3, Size::B64, word(c_rsp), word_u64(DYLD_RETURN_STUB_ADDR))) }
        };
        Some(State { regs: rf, mem: mem4, mapped: mapped2, status: Status::Running, trace_log: Seq::empty() })
    }
}
/// Extern symbol resolver passed to `MachineCfg.extern_at`, mapping extern stubs and the macOS dyld exit stub.
pub open(pub) ghost fn image_extern_resolver(img: Image, w: ExeWorld) -> (res: ghost fn(Word) -> Option<ExternSym>) ensures (img.os == ObjOs::MacOs) ==> res(word_u64(DYLD_RETURN_STUB_ADDR)).is_some() {
    let bounds = w.ext_bounds;
    move |target: Word| -> Option<ExternSym> { let pcu = u64::narrow(word_nat(target)); if img.os == ObjOs::MacOs && pcu == DYLD_RETURN_STUB_ADDR { Some(ExternSym { sym_id: DYLD_RETURN_SYM_RAW, footprint: Seq::empty(), stack_bound: 0 }) } else { match resolve_extern_pc(&img, pcu) { Some(sid) => { let (fp, sb) = bounds(sid.0); Some(ExternSym { sym_id: sid.0, footprint: fp, stack_bound: sb }) } None => None } } }
}
/// Runs loaded executable `img` from `s0` in `w` for `n` architectural steps.
pub open(pub) ghost fn run_exe(img: Image, s0: State, w: ExeWorld, n: Nat) -> (out: State) ensures (n == 0) ==> out == s0 {
    let (tos, ext_at) = (match img.os { ObjOs::Linux => TargetOs::Linux, ObjOs::MacOs => TargetOs::MacOs }, image_extern_resolver(img, w));
    match img.arch { ObjArch::A64 => run_machine(&MachineCfg { os: tos, conv: a64_conv::conv(), decode: a64_decode::decode, lift: a64_lift::lift, extern_at: ext_at, max_insn_bytes: 4 }, &w.oracle, s0, n), ObjArch::X64 => run_machine(&MachineCfg { os: tos, conv: x64_conv::conv(), decode: x64_decode::decode, lift: x64_lift::lift, extern_at: ext_at, max_insn_bytes: 15 }, &w.oracle, s0, n) }
}
/// Certified stack frame record of one internal function or declared stack bound of one extern.
pub ghost struct FrameEntry { pub sym: SymId, pub frame_bytes: Nat, pub callees: Seq<SymId>, pub has_indirect_call: bool }
/// Printed frame table accompanying `exe_satisfies` (`tl-replay --print`).
pub ghost struct FrameTable { pub entries: Seq<FrameEntry> }
/// Looks up `sym` in `entries`.
pub open(pub) ghost fn find_frame_entry(entries: Seq<FrameEntry>, sym: SymId, idx: Nat) -> (res: Option<FrameEntry>) requires idx <= entries.len() ensures match res { Some(fe) => sym_id_eq(fe.sym, sym), None => true } decreases entries.len() - idx { if idx == entries.len() { None } else if sym_id_eq(entries[idx].sym, sym) { Some(entries[idx]) } else { find_frame_entry(entries, sym, idx + 1) } }
/// Computes worst-case call-tree stack bytes from `sym` within `depth_left` edges (`Inf` on recursion).
pub open(pub) ghost fn stack_need_from(entries: Seq<FrameEntry>, sym: SymId, depth_left: Nat) -> (need: NatInf) ensures find_frame_entry(entries, sym, 0).is_none() ==> need == NatInf::Inf decreases depth_left {
    let Some(fe) = find_frame_entry(entries, sym, 0) else { return NatInf::Inf; };
    if fe.has_indirect_call { NatInf::Inf } else if fe.callees.len() == 0 { NatInf::Fin(fe.frame_bytes) } else if depth_left == 0 { NatInf::Inf } else { match max_callee_need(entries, fe.callees, 0, (depth_left - 1) as Nat) { NatInf::Inf => NatInf::Inf, NatInf::Fin(sub) => NatInf::Fin(fe.frame_bytes + sub) } }
}
/// Maximum `stack_need_from` across sibling callees `callees[idx..]`.
pub open(pub) ghost fn max_callee_need(entries: Seq<FrameEntry>, callees: Seq<SymId>, idx: Nat, next_depth: Nat) -> (m: NatInf) requires idx <= callees.len() ensures (idx == callees.len()) ==> m == NatInf::Fin(0) decreases (next_depth, callees.len() - idx) {
    if idx == callees.len() { NatInf::Fin(0) } else { match (stack_need_from(entries, callees[idx], next_depth), max_callee_need(entries, callees, idx + 1, next_depth)) { (NatInf::Inf, _) | (_, NatInf::Inf) => NatInf::Inf, (NatInf::Fin(a), NatInf::Fin(b)) => NatInf::Fin(if a >= b { a } else { b }) } }
}
/// Largest sum of certified frame sizes and extern stack bounds from `img.entry` (`Inf` on recursion).
pub open(pub) ghost fn stack_need(img: Image, frames: FrameTable) -> (need: NatInf) ensures find_symbol_by_vaddr(&img, img.entry).is_none() ==> need == NatInf::Inf { match find_symbol_by_vaddr(&img, img.entry) { Some(entry_sym) => stack_need_from(frames.entries, entry_sym, frames.entries.len()), None => NatInf::Inf } }
/// Requested main stack size `S` embedded in `img` (`LC_MAIN` on macOS, `_start`-checked limit on Linux).
pub open(pub) ghost fn stack_size(img: Image) -> (s: NatInf) ensures s == NatInf::Fin(img.stack_bytes) { NatInf::Fin(img.stack_bytes) }
/// The release statement: for a well-formed `img`, in every world keeping `ext`
/// against `img`'s slid segments, and for every valid load slide disjoint from the stack, every
/// finished run of `img` satisfies `P`.
pub open(pub) ghost fn exe_satisfies(img: Image, ext: Contracts, frames: FrameTable, P: ghost fn(ExeTrace, ExeOutcome) -> bool) -> Prop {
    wf_image(&img) && forall w: ExeWorld, slide: Slide {
        (slide_valid(&img, slide)
            && stack_disjoint_from_image(&img, slide, &w)
            && w.keeps_for(ext, image_mem_ranges(img.segments, slide, 0)))
            ==> match load(img, slide, w) {
                None => false,
                Some(s0) => forall n: Nat { let s = run_exe(img, s0, w, n); match s.status { Running => true, Exhausted => stack_need(img, frames) > stack_size(img), Fault => false, Exited(code) => P(s.trace(), ExeOutcome::Exit(code)), Trapped(pc, imm, x0) => P(s.trace(), ExeOutcome::Trap(pc, imm, x0)) } },
            }
    }
}
/// The contracts can be kept together: their answer functions give a world.
pub open(pub) ghost fn ext_satisfiable(ext: Contracts) -> Prop { exists w: ExeWorld { w.keeps(ext) } }
/// Source-level trap kind mapped by `layout_check`'s PC-to-site map.
pub enum TrapSiteKind { Overflow, Bounds, DivZero, Narrow, Unreachable, Requires, Abort(u16) }
impl Eq for TrapSiteKind { open(pub) fn eq(&self, o: &TrapSiteKind) -> bool { match (self, o) { (TrapSiteKind::Overflow, TrapSiteKind::Overflow) | (TrapSiteKind::Bounds, TrapSiteKind::Bounds) | (TrapSiteKind::DivZero, TrapSiteKind::DivZero) | (TrapSiteKind::Narrow, TrapSiteKind::Narrow) | (TrapSiteKind::Unreachable, TrapSiteKind::Unreachable) | (TrapSiteKind::Requires, TrapSiteKind::Requires) => true, (TrapSiteKind::Abort(a), TrapSiteKind::Abort(b)) => *a == *b, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// One kernel-checked `(vaddr, imm16) -> TrapSiteKind` entry in an image's trap site map.
pub ghost struct TrapSite { pub vaddr: u64, pub imm16: u16, pub fun: SymId, pub kind: TrapSiteKind }
/// Resolves hardware trap observation `(pc, imm16, x0)` at `slide` against `sites`.
pub open(pub) ghost fn resolve_trap_site(sites: Seq<TrapSite>, slide: Slide, pc: Word, imm16: u16, x0: Word, idx: Nat) -> (res: Option<TrapSiteKind>) requires idx <= sites.len() ensures (idx == sites.len()) ==> res.is_none() decreases sites.len() - idx {
    if idx == sites.len() { None } else { let st = sites[idx]; if slide.0 + (st.vaddr as Nat) == word_nat(pc) && st.imm16 == imm16 { match st.kind { TrapSiteKind::Abort(code) => if word_nat(x0) == (code as Nat) { Some(TrapSiteKind::Abort(code)) } else { None }, other => Some(other) } } else { resolve_trap_site(sites, slide, pc, imm16, x0, idx + 1) } }
}
/// Generated `main::model` carrier for release laws over `fn main`.
pub ghost struct MainModel { pub run: ghost fn(ExeWorld, Nat) -> Option<(ExeOutcome, ExeTrace)> }
impl MainModel {
    /// `main`'s model finishes at some fuel bound in world `w` with `(out, t)`.
    pub open(pub) fn finishes(&self, w: ExeWorld, out: ExeOutcome, t: ExeTrace) -> Prop { exists n: Nat { (self.run)(w, n) == Some((out, t)) } }
    /// `main`'s model exits cleanly with status `code` and world trace `t` (`cli_program.tl`).
    pub open(pub) fn returns_with(&self, w: ExeWorld, t: ExeTrace, code: u8) -> Prop { self.finishes(w, ExeOutcome::Exit(code), t) }
    /// `main`'s model traps at a site in `sites` (under `slide`) matching `kind` with trace `t`.
    pub open(pub) fn traps_with(&self, w: ExeWorld, t: ExeTrace, sites: Seq<TrapSite>, slide: Slide, kind: TrapSiteKind) -> Prop { exists pc: Word, imm: u16, x0: Word { self.finishes(w, ExeOutcome::Trap(pc, imm, x0), t) && resolve_trap_site(sites, slide, pc, imm, x0, 0) == Some(kind) } }
}
/// Free predicate `finishes` re-exported by `std::os`.
pub open(pub) ghost fn finishes(m: MainModel, w: ExeWorld, out: ExeOutcome, t: ExeTrace) -> Prop { m.finishes(w, out, t) }
/// Free predicate `returns_with` re-exported by `std::os`.
pub open(pub) ghost fn returns_with(m: MainModel, w: ExeWorld, t: ExeTrace, code: u8) -> Prop { m.returns_with(w, t, code) }
/// Free predicate `traps_with` re-exported by `std::os`.
pub open(pub) ghost fn traps_with(m: MainModel, w: ExeWorld, t: ExeTrace, sites: Seq<TrapSite>, slide: Slide, kind: TrapSiteKind) -> Prop { m.traps_with(w, t, sites, slide, kind) }
/// Exported C-ABI function specification printed by `tl-replay --print`.
pub ghost struct ExportSpec { pub param_tys: Seq<LayoutId>, pub ret_ty: LayoutId, pub frame_need: NatInf, pub trap_sites: Seq<TrapSite>, pub footprint: ghost fn(Seq<AbiVal>) -> Footprint, pub requires_pred: ghost fn(Seq<AbiVal>, MemView) -> Prop, pub model: ghost fn(Seq<AbiVal>, MemView, ExeWorld, Nat) -> Option<(Result<(AbiVal, MemView), TrapSiteKind>, ExeTrace)>, pub ensures_pred: ghost fn(Seq<AbiVal>, MemView, AbiVal, MemView, ExeTrace) -> Prop }
/// One exported function: C-ABI entry (`AAPCS64` / `SysV`) per `Repr` over checked `layouts` implies return value, callee-saved regs, stack/memory framing, or trap site matching `f.model`.
pub open(pub) ghost fn fn_certified(img: Image, sym: SymId, layouts: LayoutTable, f: ExportSpec) -> Prop {
    wf_image(&img) && wf_layout(&layouts) && match find_symbol(&img, sym) { None => false, Some(sinfo) => sinfo.defined && forall w: ExeWorld, slide: Slide, s0: State, args: Seq<AbiVal> {
        let (pre_rf, pre_mv, pc_r) = (state_abi_regs(&s0.regs), state_mem_view(&s0.mem, &s0.mapped), if img.arch == ObjArch::A64 { A64_PC } else { X64_RIP });
        let (entry_sp, ret_pc) = if img.arch == ObjArch::A64 { (pre_rf(A64_SP), pre_rf(A64_LR) as Nat) } else { (pre_rf(X64_RSP), word_nat(mem_read(&s0.mem, Size::B64, word_u64(pre_rf(X64_RSP))))) };
        (slide_valid(&img, slide) && mapped_wf(&s0.mapped) && s0.status == Status::Running && s0.trace_log.len() == 0 && word_nat(reg_get(&s0.regs, pc_r)) == slide.0 + (sinfo.vaddr as Nat) && c_entry_ok(img.arch, img.os, &layouts, f.param_tys, f.ret_ty, args, pre_rf, pre_mv) && (f.requires_pred)(args, pre_mv))
            ==> forall n: Nat {
                let s = run_exe(img, s0, w, n);
                match s.status {
                    Running => word_nat(reg_get(&s.regs, pc_r)) != ret_pc || exists ret_v: AbiVal, k: Nat {
                        let (post_rf, post_mv, fp, stk_lo, stk_hi) = (state_abi_regs(&s.regs), state_mem_view(&s.mem, &s.mapped), (f.footprint)(args), s0.mapped.stack.base, s0.mapped.stack.base + s0.mapped.stack.len);
                        let framed = forall addr: u64 { ((((addr as Nat) >= (entry_sp as Nat) && (addr as Nat) < stk_hi) || !((addr as Nat) >= stk_lo && (addr as Nat) < stk_hi)) && !in_footprint(fp, addr)) ==> post_mv(addr) == pre_mv(addr) };
                        c_return_ok(img.arch, img.os, &layouts, f.ret_ty, &ret_v, pre_rf, pre_mv, post_rf, post_mv) && framed && (f.ensures_pred)(args, pre_mv, ret_v, post_mv, s.trace()) && (f.model)(args, pre_mv, w, k) == Some((Ok((ret_v, post_mv)), s.trace()))
                    },
                    Exhausted => f.frame_need > stack_size(img), Fault | Exited(_) => false,
                    Trapped(pc, imm, x0) => exists tk: TrapSiteKind, k: Nat { resolve_trap_site(f.trap_sites, slide, pc, imm, x0, 0) == Some(tk) && (f.model)(args, pre_mv, w, k) == Some((Err(tk), s.trace())) },
                }
            }
    } }
}
/// Any extern contract bundle that enables thread creation fails `w.keeps(ext)` today.
pub law threads_rejected_by_exe_world(w: ExeWorld, ext: Contracts) requires ext.allows_threads ensures !w.keeps(ext) by crush([ExeWorld::keeps, ExeWorld::keeps_for]);
