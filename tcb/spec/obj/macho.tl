//! macOS 64-bit Mach-O (`MH_EXECUTE`) parser specification (`tcb/spec/obj/macho.tl`).

use crate::spec::obj::reloc::{Fixup, SegPerm, Segment, SymId, Symbol, read_cstr_bounded, read_u16_le, read_u32_le, read_u64_le, seq_bytes_eq, seq_eq_slice};

/// Little-endian 64-bit Mach-O magic.
pub const MH_MAGIC_64: u32 = 0xfeed_facf;
/// Executable Mach-O file type.
pub const MH_EXECUTE: u32 = 2;
/// x86-64 CPU type.
pub const CPU_TYPE_X86_64: u32 = 0x0100_0007;
/// ARM64 CPU type.
pub const CPU_TYPE_ARM64: u32 = 0x0100_000c;
/// Default macOS main stack size (`8 MiB`) when `LC_MAIN.stacksize == 0`.
pub const DEFAULT_MACOS_STACK_BYTES: u64 = 8_388_608;
/// `VM_PROT_READ` flag.
pub const VM_PROT_READ: u32 = 1;
/// `VM_PROT_WRITE` flag.
pub const VM_PROT_WRITE: u32 = 2;
/// `VM_PROT_EXECUTE` flag.
pub const VM_PROT_EXECUTE: u32 = 4;
/// Accumulator over Mach-O load commands.
pub ghost struct MachoCmdAcc { pub segments: Seq<Segment>, pub text_vmaddr: Option<u64>, pub main_cmd: Option<(u64, Nat)>, pub symtab_cmd: Option<(Nat, Nat, Nat, Nat)>, pub fixups_cmd: Option<(Nat, Nat)> }
/// Validated macOS Mach-O 64 image components.
pub ghost struct MachoParsed { pub cputype: u32, pub entry: u64, pub stack_bytes: Nat, pub segments: Seq<Segment>, pub fixups: Seq<Fixup>, pub symbols: Seq<Symbol> }
/// Trims trailing NUL bytes from a fixed 16-byte Mach-O name field.
pub open(pub) ghost fn trim_nul16(raw: Seq<u8>, idx: Nat) -> (out: Seq<u8>) requires idx <= raw.len() ensures out.len() <= raw.len() - idx decreases raw.len() - idx { if idx >= raw.len() || raw[idx] == 0u8 { Seq::empty() } else { Seq::from([raw[idx]]) ++ trim_nul16(raw, idx + 1) } }
/// Sole permitted macOS dynamic library `/usr/lib/libSystem.B.dylib`.
pub open(pub) ghost fn is_allowed_macos_dylib(path: Seq<u8>) -> (ok: bool) ensures ok == seq_eq_slice(path, b"/usr/lib/libSystem.B.dylib") { seq_eq_slice(path, b"/usr/lib/libSystem.B.dylib") }
/// Decodes Mach-O `initprot` (`VM_PROT_*`), refusing `W+X` or unreadable segments.
pub open(pub) ghost fn decode_macho_perm(prot: u32) -> (res: Option<SegPerm>) ensures ((prot & (VM_PROT_WRITE | VM_PROT_EXECUTE)) == (VM_PROT_WRITE | VM_PROT_EXECUTE)) ==> res.is_none() { let (r, w, x) = ((prot & VM_PROT_READ) != 0u32, (prot & VM_PROT_WRITE) != 0u32, (prot & VM_PROT_EXECUTE) != 0u32); if !r || (w && x) { None } else if x { Some(SegPerm::RX) } else if w { Some(SegPerm::RW) } else { Some(SegPerm::R) } }
/// Verifies every `section_64` in `[idx..nsects)` has no non-empty `__mod_init_func` (`0x9`) or `__init_offsets` (`0x16`).
pub open(pub) ghost fn macho_sections_clean(file: Seq<u8>, sec_base: Nat, idx: Nat, nsects: Nat) -> (ok: bool) requires idx <= nsects ensures (idx == nsects) ==> ok decreases nsects - idx {
    if idx == nsects { return true; }
    let off = sec_base + (idx * 80); if off + 80 > file.len() { return false; }
    let (sname, Some(sz), Some(flags)) = (trim_nul16(file[off..off + 16], 0), read_u64_le(file, off + 40), read_u32_le(file, off + 64)) else { return false; };
    let stype = flags & 0xffu32; !((stype == 0x9u32 || stype == 0x16u32 || seq_eq_slice(sname, b"__mod_init_func") || seq_eq_slice(sname, b"__init_offsets")) && sz != 0u64) && macho_sections_clean(file, sec_base, idx + 1, nsects)
}
/// Scans Mach-O load commands `[idx..ncmds)` within `[off, cmd_end)`.
pub open(pub) ghost fn scan_macho_cmds(file: Seq<u8>, off: Nat, cmd_end: Nat, idx: Nat, ncmds: Nat, acc: MachoCmdAcc) -> (res: Option<MachoCmdAcc>) requires off <= cmd_end && cmd_end <= file.len() && idx <= ncmds ensures (idx == ncmds && off == cmd_end) ==> res == Some(acc) decreases ncmds - idx {
    if idx == ncmds { return if off == cmd_end { Some(acc) } else { None }; }
    if off + 8 > cmd_end { return None; }
    let (Some(cmd), Some(csz_u)) = (read_u32_le(file, off), read_u32_le(file, off + 4)) else { return None; };
    let (csz, next_off) = (csz_u as Nat, off + (csz_u as Nat));
    if csz < 8 || next_off > cmd_end || cmd == 0x1au32 || cmd == 0x11u32 || cmd == 0x5u32 || cmd == 0x22u32 || cmd == 0x8000_0022u32 { return None; }
    if cmd == 0xcu32 || cmd == 0x20u32 || cmd == 0x8000_0018u32 || cmd == 0x8000_001fu32 || cmd == 0x8000_0020u32 || cmd == 0x8000_0023u32 {
        let Some(srel) = read_u32_le(file, off + 8) else { return None; };
        if csz < 24 || off + (srel as Nat) >= next_off { return None; }
        let Some(path) = read_cstr_bounded(file, off + (srel as Nat), next_off) else { return None; };
        return if is_allowed_macos_dylib(path) { scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, acc) } else { None };
    }
    if cmd == 0x19u32 {
        if csz < 72 { return None; }
        let segname = trim_nul16(file[off + 8..off + 24], 0);
        let (Some(vmaddr), Some(vmsize), Some(fileoff), Some(filesize), Some(initprot), Some(nsects_u)) = (read_u64_le(file, off + 24), read_u64_le(file, off + 32), read_u64_le(file, off + 40), read_u64_le(file, off + 48), read_u32_le(file, off + 60), read_u32_le(file, off + 64)) else { return None; };
        if 72 + ((nsects_u as Nat) * 80) > csz || !macho_sections_clean(file, off + 72, 0, nsects_u as Nat) { return None; }
        if seq_eq_slice(segname, b"__PAGEZERO") || seq_eq_slice(segname, b"__LINKEDIT") || vmsize == 0u64 { return if seq_eq_slice(segname, b"__PAGEZERO") && initprot != 0u32 { None } else { scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, acc) }; }
        let Some(perm) = decode_macho_perm(initprot) else { return None; };
        let (foff, fsz, msz) = (fileoff as Nat, filesize as Nat, vmsize as Nat);
        if fsz > msz || foff + fsz > file.len() || (vmaddr as Nat) + msz > (u64::MAX as Nat) { return None; }
        let seg = Segment { vaddr: vmaddr, mem_size: vmsize, bytes: file[foff..foff + fsz] ++ Seq::filled((msz - fsz) as Nat, 0u8), perm };
        return scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, MachoCmdAcc { segments: acc.segments.push(seg), text_vmaddr: if seq_eq_slice(segname, b"__TEXT") { Some(vmaddr) } else { acc.text_vmaddr }, ..acc });
    }
    if cmd == 0x8000_0028u32 { if csz < 24 || acc.main_cmd.is_some() { return None; } let (Some(entryoff), Some(stacksz)) = (read_u64_le(file, off + 8), read_u64_le(file, off + 16)) else { return None; }; return scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, MachoCmdAcc { main_cmd: Some((entryoff, if stacksz == 0u64 { DEFAULT_MACOS_STACK_BYTES as Nat } else { stacksz as Nat })), ..acc }); }
    if cmd == 0x2u32 { if csz < 24 || acc.symtab_cmd.is_some() { return None; } let (Some(so), Some(ns), Some(sto), Some(sts)) = (read_u32_le(file, off + 8), read_u32_le(file, off + 12), read_u32_le(file, off + 16), read_u32_le(file, off + 20)) else { return None; }; return scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, MachoCmdAcc { symtab_cmd: Some((so as Nat, ns as Nat, sto as Nat, sts as Nat)), ..acc }); }
    if cmd == 0x8000_0034u32 { if csz < 16 || acc.fixups_cmd.is_some() { return None; } let (Some(doff), Some(dsz)) = (read_u32_le(file, off + 8), read_u32_le(file, off + 12)) else { return None; }; return scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, MachoCmdAcc { fixups_cmd: Some((doff as Nat, dsz as Nat)), ..acc }); }
    if cmd == 0xbu32 || cmd == 0xeu32 || cmd == 0x1bu32 || cmd == 0x1du32 || cmd == 0x26u32
        || cmd == 0x29u32 || cmd == 0x2au32 || cmd == 0x32u32 || cmd == 0x8000_0033u32
    {
        scan_macho_cmds(file, next_off, cmd_end, idx + 1, ncmds, acc)
    } else {
        None
    }
}
/// Parses `LC_SYMTAB` `nlist_64` records `[idx..nsyms)`.
pub open(pub) ghost fn parse_macho_syms(file: Seq<u8>, symoff: Nat, stroff: Nat, strend: Nat, idx: Nat, nsyms: Nat) -> (res: Option<Seq<Symbol>>) requires idx <= nsyms && nsyms <= (u32::MAX as Nat) + 1 && stroff <= strend && strend <= file.len() ensures (idx == nsyms) ==> res == Some(Seq::empty()) decreases nsyms - idx {
    if idx == nsyms { return Some(Seq::empty()); }
    let base = symoff + (idx * 16); if base + 16 > file.len() { return None; }
    let (Some(strx), Some(n_val)) = (read_u32_le(file, base), read_u64_le(file, base + 8)) else { return None; };
    let (n_type, name_pos) = (file[base + 4], stroff + (strx as Nat));
    if (n_type & 0xe0u8) != 0u8 { return parse_macho_syms(file, symoff, stroff, strend, idx + 1, nsyms); }
    if name_pos > strend { return None; }
    let Some(name) = read_cstr_bounded(file, name_pos, strend) else { return None; };
    match parse_macho_syms(file, symoff, stroff, strend, idx + 1, nsyms) { Some(r) => Some(Seq::from([Symbol { id: SymId(u32::narrow(idx)), name, vaddr: n_val, size: 0u64, defined: (n_type & 0x0eu8) == 0x0eu8 }]) ++ r), None => None }
}
/// Resolves an imported symbol name in `syms` to its undefined extern `SymId`.
pub open(pub) ghost fn lookup_extern_sym(syms: Seq<Symbol>, want: Seq<u8>, idx: Nat) -> (res: Option<SymId>) requires idx <= syms.len() ensures (idx == syms.len()) ==> res.is_none() decreases syms.len() - idx { if idx == syms.len() { None } else if !syms[idx].defined && seq_bytes_eq(syms[idx].name, want) { Some(syms[idx].id) } else { lookup_extern_sym(syms, want, idx + 1) } }
/// Walks one 4-byte-strided `DYLD_CHAINED_PTR_64` (`2`) / `PTR_64_OFFSET` (`6`) page chain.
pub open(pub) ghost fn walk_chained_page(file: Seq<u8>, text_base: u64, seg_vaddr: u64, seg_foff: Nat, page_rel: Nat, in_page: Nat, ptr_fmt: u16, imp_base: Nat, imp_cnt: Nat, sym_pool: Nat, fix_end: Nat, syms: Seq<Symbol>, budget: Nat) -> (res: Option<Seq<Fixup>>) requires sym_pool <= fix_end && fix_end <= file.len() ensures (budget == 0) ==> res.is_none() decreases budget {
    if budget == 0 || (seg_vaddr as Nat) + page_rel + in_page > (u64::MAX as Nat) { return None; }
    let slot_rel = page_rel + in_page; let Some(raw) = read_u64_le(file, seg_foff + slot_rel) else { return None; };
    let (vaddr, next_steps) = (u64::narrow((seg_vaddr as Nat) + slot_rel), ((raw >> 51u32) & 0xfffu64) as Nat);
    let fx = if ((raw >> 63u32) & 1u64) == 1u64 {
        let (ordinal, ar) = ((raw & 0xff_ffffu64) as Nat, (raw >> 24u32) & 0xffu64);
        if ordinal >= imp_cnt || imp_base + ((ordinal + 1) * 4) > fix_end { return None; }
        let Some(imp_w) = read_u32_le(file, imp_base + (ordinal * 4)) else { return None; };
        let noff = sym_pool + (((imp_w >> 9u32) & 0x7f_ffffu32) as Nat); if noff > fix_end { return None; }
        let Some(iname) = read_cstr_bounded(file, noff, fix_end) else { return None; };
        let Some(sid) = lookup_extern_sym(syms, iname, 0) else { return None; };
        Fixup::Bind64 { vaddr, sym: sid, addend: if ar >= 128u64 { i64::narrow((ar as Int) - 256) } else { i64::narrow(ar as Int) } }
    } else {
        let (tgt, high8) = (raw & 0x000f_ffff_ffffu64, ((raw >> 43u32) & 0xffu64) << 56u32);
        let target_vaddr = if ptr_fmt == 6u16 { if (text_base as Nat) + (tgt as Nat) > (u64::MAX as Nat) { return None; } else { u64::narrow((text_base as Nat) + (tgt as Nat)) } } else { tgt };
        Fixup::Rebase64 { vaddr, target_vaddr, addend: high8 }
    };
    if next_steps == 0 { Some(Seq::from([fx])) } else if in_page + (next_steps * 4) >= 16384 { None } else { match walk_chained_page(file, text_base, seg_vaddr, seg_foff, page_rel, in_page + (next_steps * 4), ptr_fmt, imp_base, imp_cnt, sym_pool, fix_end, syms, (budget - 1) as Nat) { Some(rest) => Some(Seq::from([fx]) ++ rest), None => None } }
}
/// Walks all pages `[page_idx..page_cnt)` of one `dyld_chained_starts_in_segment` record.
pub open(pub) ghost fn walk_seg_pages(file: Seq<u8>, text_base: u64, seg_vaddr: u64, seg_foff: Nat, page_sz: Nat, starts_off: Nat, page_idx: Nat, page_cnt: Nat, ptr_fmt: u16, imp_base: Nat, imp_cnt: Nat, sym_pool: Nat, fix_end: Nat, syms: Seq<Symbol>) -> (res: Option<Seq<Fixup>>) requires page_idx <= page_cnt && sym_pool <= fix_end && fix_end <= file.len() ensures (page_idx == page_cnt) ==> res == Some(Seq::empty()) decreases page_cnt - page_idx {
    if page_idx == page_cnt { return Some(Seq::empty()); }
    let Some(pstart) = read_u16_le(file, starts_off + (page_idx * 2)) else { return None; };
    let head = if pstart == 0xffffu16 { Seq::empty() } else { let Some(c) = walk_chained_page(file, text_base, seg_vaddr, seg_foff, page_idx * page_sz, pstart as Nat, ptr_fmt, imp_base, imp_cnt, sym_pool, fix_end, syms, 4096) else { return None; }; c };
    match walk_seg_pages(file, text_base, seg_vaddr, seg_foff, page_sz, starts_off, page_idx + 1, page_cnt, ptr_fmt, imp_base, imp_cnt, sym_pool, fix_end, syms) { Some(tail) => Some(head ++ tail), None => None }
}
/// Parses `dyld_chained_starts_in_image` across segments `[seg_idx..seg_cnt)`.
pub open(pub) ghost fn parse_chained_segs(file: Seq<u8>, text_base: u64, starts_base: Nat, seg_idx: Nat, seg_cnt: Nat, imp_base: Nat, imp_cnt: Nat, sym_pool: Nat, fix_end: Nat, syms: Seq<Symbol>) -> (res: Option<Seq<Fixup>>) requires seg_idx <= seg_cnt && sym_pool <= fix_end && fix_end <= file.len() ensures (seg_idx == seg_cnt) ==> res == Some(Seq::empty()) decreases seg_cnt - seg_idx {
    if seg_idx == seg_cnt { return Some(Seq::empty()); }
    let Some(irel) = read_u32_le(file, starts_base + 4 + (seg_idx * 4)) else { return None; };
    let head = if irel == 0u32 { Seq::empty() } else {
        let sb = starts_base + (irel as Nat); if sb + 22 > fix_end { return None; }
        let (Some(page_sz), Some(ptr_fmt), Some(seg_off), Some(page_cnt)) = (read_u16_le(file, sb + 4), read_u16_le(file, sb + 6), read_u64_le(file, sb + 8), read_u16_le(file, sb + 20)) else { return None; };
        if (ptr_fmt != 2u16 && ptr_fmt != 6u16) || (page_sz != 4096u16 && page_sz != 16384u16) || (text_base as Nat) + (seg_off as Nat) > (u64::MAX as Nat) { return None; }
        let Some(fx) = walk_seg_pages(file, text_base, u64::narrow((text_base as Nat) + (seg_off as Nat)), seg_off as Nat, page_sz as Nat, sb + 22, 0, page_cnt as Nat, ptr_fmt, imp_base, imp_cnt, sym_pool, fix_end, syms) else { return None; };
        fx
    };
    match parse_chained_segs(file, text_base, starts_base, seg_idx + 1, seg_cnt, imp_base, imp_cnt, sym_pool, fix_end, syms) { Some(tail) => Some(head ++ tail), None => None }
}
/// Parses a 64-bit macOS `MH_EXECUTE` file, refusing unauthorized dylibs and init sections.
pub open(pub) ghost fn parse_macho64(file: Seq<u8>) -> (res: Option<MachoParsed>) ensures match res { Some(m) => (m.cputype == CPU_TYPE_ARM64 || m.cputype == CPU_TYPE_X86_64) && m.segments.len() > 0 && m.stack_bytes > 0, None => true } {
    if file.len() < 32 { return None; }
    let (Some(magic), Some(cputype), Some(filetype), Some(ncmds), Some(sizeofcmds)) = (read_u32_le(file, 0), read_u32_le(file, 4), read_u32_le(file, 12), read_u32_le(file, 16), read_u32_le(file, 20)) else { return None; };
    let cmd_end = 32 + (sizeofcmds as Nat);
    if magic != MH_MAGIC_64 || filetype != MH_EXECUTE || cmd_end > file.len() || (cputype != CPU_TYPE_ARM64 && cputype != CPU_TYPE_X86_64) { return None; }
    let Some(acc) = scan_macho_cmds(file, 32, cmd_end, 0, ncmds as Nat, MachoCmdAcc { segments: Seq::empty(), text_vmaddr: None, main_cmd: None, symtab_cmd: None, fixups_cmd: None }) else { return None; };
    let (Some(text_base), Some((entryoff, stack_bytes))) = (acc.text_vmaddr, acc.main_cmd) else { return None; };
    if acc.segments.len() == 0 || stack_bytes == 0 || (text_base as Nat) + (entryoff as Nat) > (u64::MAX as Nat) { return None; }
    let symbols = match acc.symtab_cmd { None => Seq::empty(), Some((symoff, nsyms, stroff, strsize)) => if stroff + strsize > file.len() || nsyms > (u32::MAX as Nat) + 1 { return None; } else { let Some(s) = parse_macho_syms(file, symoff, stroff, stroff + strsize, 0, nsyms) else { return None; }; s } };
    let fixups = match acc.fixups_cmd { None => Seq::empty(), Some((doff, dsz)) => if dsz == 0 { Seq::empty() } else {
        let fix_end = doff + dsz; if dsz < 28 || fix_end > file.len() { return None; }
        let (Some(ver), Some(srel), Some(irel), Some(prel), Some(icnt), Some(ifmt)) = (read_u32_le(file, doff), read_u32_le(file, doff + 4), read_u32_le(file, doff + 8), read_u32_le(file, doff + 12), read_u32_le(file, doff + 16), read_u32_le(file, doff + 20)) else { return None; };
        let (sbase, ibase, spool) = (doff + (srel as Nat), doff + (irel as Nat), doff + (prel as Nat));
        if ver != 0u32 || (icnt > 0u32 && ifmt != 1u32) || sbase + 4 > fix_end || ibase > fix_end || spool > fix_end { return None; }
        let Some(scnt) = read_u32_le(file, sbase) else { return None; };
        let Some(fxs) = parse_chained_segs(file, text_base, sbase, 0, scnt as Nat, ibase, icnt as Nat, spool, fix_end, symbols) else { return None; };
        fxs
    } };
    Some(MachoParsed { cputype, entry: u64::narrow((text_base as Nat) + (entryoff as Nat)), stack_bytes, segments: acc.segments, fixups, symbols })
}
/// Only `/usr/lib/libSystem.B.dylib` (26 bytes) passes `is_allowed_macos_dylib`; any other path length is rejected.
pub law macho_rejects_non_libsystem_dylib(evil: Seq<u8>) requires evil.len() != 26 ensures !is_allowed_macos_dylib(evil) by crush([is_allowed_macos_dylib, seq_eq_slice]);
