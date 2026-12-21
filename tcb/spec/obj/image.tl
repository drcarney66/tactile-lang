//! Unified executable `Image` model and `image(file)` specification (`tcb/spec/obj/image.tl`).
//! Verified by `tl-replay --check-exe FILE`.

use crate::spec::obj::elf::{EM_AARCH64, has_elf64_le_ident, parse_elf64};
use crate::spec::obj::macho::{CPU_TYPE_ARM64, MH_MAGIC_64, parse_macho64};
pub use crate::spec::obj::reloc::{Fixup, ObjReloc, RelocKind, SegPerm, Segment, SymId, Symbol, read_u32_le, sym_id_eq};

/// Target ISA of an executable `Image`.
#[derive(Copy)]
pub enum ObjArch { A64, X64 }
impl Eq for ObjArch { open(pub) fn eq(&self, o: &ObjArch) -> bool { match (self, o) { (ObjArch::A64, ObjArch::A64) | (ObjArch::X64, ObjArch::X64) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Target OS loader discipline (`Linux` static `ET_EXEC` vs `MacOs` slid `MH_EXECUTE`).
#[derive(Copy)]
pub enum ObjOs { Linux, MacOs }
impl Eq for ObjOs { open(pub) fn eq(&self, o: &ObjOs) -> bool { match (self, o) { (ObjOs::Linux, ObjOs::Linux) | (ObjOs::MacOs, ObjOs::MacOs) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Trusted representation of a linked executable file on disk.
pub ghost struct Image { pub arch: ObjArch, pub os: ObjOs, pub segments: Seq<Segment>, pub entry: u64, pub stack_bytes: Nat, pub fixups: Seq<Fixup>, pub symbols: Seq<Symbol> }
/// Reserved stub aperture for undefined extern symbols bound by macOS chained fixups (`0x7fff_0000_0000`).
pub const EXT_STUB_BASE: u64 = 0x7fff_0000_0000u64;
/// Byte stride between synthetic extern stub addresses (16-byte aligned).
pub const EXT_STUB_STRIDE: u64 = 16u64;
/// Target page size in bytes (`16384` on macOS A64, `4096` otherwise).
pub open(pub) fn target_page_size(arch: ObjArch, os: ObjOs) -> (pg: u64) ensures pg == 4096u64 || pg == 16384u64 { match (arch, os) { (ObjArch::A64, ObjOs::MacOs) => 16384u64, _ => 4096u64 } }
/// Deterministic synthetic trampoline address of undefined extern symbol `sym`.
pub open(pub) ghost fn ext_stub_addr(sym: SymId) -> (addr: u64) ensures addr >= EXT_STUB_BASE && ((addr & 0xfu64) == 0u64) { u64::narrow((EXT_STUB_BASE as Nat) + ((sym.0 as Nat) * (EXT_STUB_STRIDE as Nat))) }
/// Disjointness of exact byte intervals `[a_lo, a_lo + a_len)` and `[b_lo, b_lo + b_len)`.
pub open(pub) ghost fn ranges_disjoint(a_lo: Nat, a_len: Nat, b_lo: Nat, b_len: Nat) -> (disj: bool) ensures disj <==> (a_len == 0 || b_len == 0 || a_lo + a_len <= b_lo || b_lo + b_len <= a_lo) { a_len == 0 || b_len == 0 || a_lo + a_len <= b_lo || b_lo + b_len <= a_lo }
/// Whether `[vaddr, vaddr + len)` lies inside `seg` with permission `want`.
pub open(pub) ghost fn in_seg_with_perm(seg: &Segment, vaddr: u64, len: Nat, want: SegPerm) -> (ok: bool) ensures ok ==> seg.perm == want { seg.perm == want && (seg.vaddr as Nat) <= (vaddr as Nat) && (vaddr as Nat) + len <= (seg.vaddr as Nat) + (seg.mem_size as Nat) }
/// Structural well-formedness of an `Image`: non-empty, page-aligned, disjoint segments below `EXT_STUB_BASE`, `entry` in `RX`, `RW` fixups, and static Linux images.
pub open(pub) ghost fn wf_image(img: &Image) -> (ok: bool) ensures ok ==> (img.segments.len() > 0 && img.stack_bytes > 0) {
    let (pg, n) = (target_page_size(img.arch, img.os) as Nat, img.segments.len());
    n > 0 && img.stack_bytes > 0
        && forall i in 0..n { let s = img.segments[i]; s.mem_size > 0u64 && s.bytes.len() == (s.mem_size as Nat) && ((s.vaddr as Nat) % pg) == 0 && (s.vaddr as Nat) + (s.mem_size as Nat) <= (EXT_STUB_BASE as Nat) }
        && forall i in 0..n, j in 0..n { i == j || ranges_disjoint(img.segments[i].vaddr as Nat, img.segments[i].mem_size as Nat, img.segments[j].vaddr as Nat, img.segments[j].mem_size as Nat) }
        && (img.arch != ObjArch::A64 || ((img.entry & 3u64) == 0u64))
        && exists i in 0..n { in_seg_with_perm(&img.segments[i], img.entry, 4, SegPerm::RX) }
        && (img.os != ObjOs::Linux || (img.fixups.len() == 0 && forall k in 0..img.symbols.len() { img.symbols[k].defined }))
        && forall f in 0..img.fixups.len() { let va = match img.fixups[f] { Fixup::Rebase64 { vaddr, .. } => vaddr, Fixup::Bind64 { vaddr, .. } => vaddr }; exists i in 0..n { in_seg_with_perm(&img.segments[i], va, 8, SegPerm::RW) } }
}
/// Top-level executable parser `image(file)` refusing dynamic/init-hook loader features.
pub open(pub) ghost fn image(file: Seq<u8>) -> (res: Option<Image>) ensures match res { Some(img) => wf_image(&img), None => true } {
    let cand = if has_elf64_le_ident(file) {
        let Some(p) = parse_elf64(file) else { return None; };
        Image { arch: if p.machine == EM_AARCH64 { ObjArch::A64 } else { ObjArch::X64 }, os: ObjOs::Linux, segments: p.segments, entry: p.entry, stack_bytes: p.stack_bytes, fixups: Seq::empty(), symbols: p.symbols }
    } else if read_u32_le(file, 0) == Some(MH_MAGIC_64) {
        let Some(m) = parse_macho64(file) else { return None; };
        Image { arch: if m.cputype == CPU_TYPE_ARM64 { ObjArch::A64 } else { ObjArch::X64 }, os: ObjOs::MacOs, segments: m.segments, entry: m.entry, stack_bytes: m.stack_bytes, fixups: m.fixups, symbols: m.symbols }
    } else { return None; };
    if wf_image(&cand) { Some(cand) } else { None }
}
/// Recursive symbol lookup by `SymId` starting at `idx`.
pub open(pub) ghost fn find_symbol_at(syms: Seq<Symbol>, sym: SymId, idx: Nat) -> (res: Option<Symbol>) requires idx <= syms.len() ensures match res { Some(s) => sym_id_eq(s.id, sym), None => true } decreases syms.len() - idx {
    if idx == syms.len() { None } else if sym_id_eq(syms[idx].id, sym) { Some(syms[idx]) } else { find_symbol_at(syms, sym, idx + 1) }
}
/// Looks up `sym` by `SymId` in `img.symbols`.
pub open(pub) ghost fn find_symbol(img: &Image, sym: SymId) -> (res: Option<Symbol>) ensures match res { Some(s) => sym_id_eq(s.id, sym), None => true } { find_symbol_at(img.symbols, sym, 0) }
/// Recursive defined-symbol lookup by unslid `vaddr` starting at `idx`.
pub open(pub) ghost fn find_symbol_by_vaddr_at(syms: Seq<Symbol>, vaddr: u64, idx: Nat) -> (res: Option<SymId>) requires idx <= syms.len() ensures (idx == syms.len()) ==> res.is_none() decreases syms.len() - idx {
    if idx == syms.len() { None } else if syms[idx].defined && syms[idx].vaddr == vaddr { Some(syms[idx].id) } else { find_symbol_by_vaddr_at(syms, vaddr, idx + 1) }
}
/// Finds the defined symbol in `img` at unslid `vaddr` (e.g. `img.entry`).
pub open(pub) ghost fn find_symbol_by_vaddr(img: &Image, vaddr: u64) -> (res: Option<SymId>) ensures res == find_symbol_by_vaddr_at(img.symbols, vaddr, 0) { find_symbol_by_vaddr_at(img.symbols, vaddr, 0) }
/// Recursive extern trampoline lookup starting at `idx`.
pub open(pub) ghost fn resolve_extern_pc_at(syms: Seq<Symbol>, pc: u64, idx: Nat) -> (res: Option<SymId>) requires idx <= syms.len() ensures match res { Some(sid) => ext_stub_addr(sid) == pc, None => true } decreases syms.len() - idx {
    if idx == syms.len() { None } else if !syms[idx].defined && ext_stub_addr(syms[idx].id) == pc { Some(syms[idx].id) } else { resolve_extern_pc_at(syms, pc, idx + 1) }
}
/// Resolves `pc` to an undefined extern `SymId` when `pc` targets an extern trampoline stub.
pub open(pub) ghost fn resolve_extern_pc(img: &Image, pc: u64) -> (res: Option<SymId>) ensures match res { Some(sid) => ext_stub_addr(sid) == pc, None => true } { resolve_extern_pc_at(img.symbols, pc, 0) }
/// Every accepted Linux `Image` is static: zero load-time fixups and zero undefined extern symbols.
pub law linux_image_is_strictly_static(file: Seq<u8>, img: Image) requires image(file) == Some(img) && img.os == ObjOs::Linux ensures img.fixups.len() == 0 && forall k in 0..img.symbols.len() { img.symbols[k].defined } by crush([image, wf_image]);
