//! Static Linux `ET_EXEC` ELF64 parser specification (`tcb/spec/obj/elf.tl`).

use crate::spec::obj::reloc::{SegPerm, Segment, SymId, Symbol, read_cstr_bounded, read_u16_le, read_u32_le, read_u64_le};

/// Static executable `e_type` (`ET_EXEC = 2`).
pub const ET_EXEC: u16 = 2;
/// AMD x86-64 `e_machine` tag.
pub const EM_X86_64: u16 = 62;
/// ARM AArch64 `e_machine` tag.
pub const EM_AARCH64: u16 = 183;
/// Default Linux main stack size (`8 MiB`) when `PT_GNU_STACK.p_memsz == 0`.
pub const DEFAULT_LINUX_STACK_BYTES: u64 = 8_388_608;
/// ELF segment execute flag.
pub const PF_X: u32 = 1;
/// ELF segment write flag.
pub const PF_W: u32 = 2;
/// ELF segment read flag.
pub const PF_R: u32 = 4;
/// Validated static Linux `ET_EXEC` ELF64 components.
pub ghost struct ElfParsed { pub machine: u16, pub entry: u64, pub stack_bytes: Nat, pub segments: Seq<Segment>, pub symbols: Seq<Symbol> }
/// Checks the 16-byte ELF64 little-endian magic prefix `\x7fELF` (`ELFCLASS64 = 2`, `ELFDATA2LSB = 1`).
pub open(pub) ghost fn has_elf64_le_ident(file: Seq<u8>) -> (ok: bool) ensures ok ==> file.len() >= 16 { file.len() >= 16 && file[0] == 0x7fu8 && file[1] == b'E' && file[2] == b'L' && file[3] == b'F' && file[4] == 2u8 && file[5] == 1u8 && file[6] == 1u8 }
/// Converts `p_flags` to `SegPerm`, refusing `W+X` or unreadable segments.
pub open(pub) ghost fn decode_elf_perm(flags: u32) -> (res: Option<SegPerm>) ensures ((flags & (PF_W | PF_X)) == (PF_W | PF_X)) ==> res.is_none() { let (r, w, x) = ((flags & PF_R) != 0u32, (flags & PF_W) != 0u32, (flags & PF_X) != 0u32); if !r || (w && x) { None } else if x { Some(SegPerm::RX) } else if w { Some(SegPerm::RW) } else { Some(SegPerm::R) } }
/// Checks that `[off, end)` dynamic entries carry no `DT_NEEDED`, init/fini hooks, or dynamic relocations.
pub open(pub) ghost fn elf_dynamic_table_clean(file: Seq<u8>, off: Nat, end: Nat) -> (ok: bool) requires off <= end && end <= file.len() ensures (off == end) ==> ok decreases end - off {
    if off + 16 > end { return off == end; }
    let (Some(tag), Some(val)) = (read_u64_le(file, off), read_u64_le(file, off + 8)) else { return false; };
    if tag == 0u64 { true } else if tag == 1u64 || tag == 12u64 || tag == 13u64 || tag == 23u64 || tag == 7u64 || tag == 17u64 || tag == 36u64 { false }
    else { !((tag == 2u64 || tag == 8u64 || tag == 18u64 || tag == 35u64 || tag == 25u64 || tag == 26u64 || tag == 27u64 || tag == 28u64 || tag == 32u64 || tag == 33u64) && val != 0u64) && elf_dynamic_table_clean(file, off + 16, end) }
}
/// Scans ELF64 program headers `[idx..count)`, collecting `PT_LOAD` (`1`) segments and `PT_GNU_STACK` (`0x6474_e551`) size.
pub open(pub) ghost fn parse_elf_phdrs(file: Seq<u8>, phoff: Nat, phentsize: Nat, idx: Nat, count: Nat, stack_acc: Nat) -> (res: Option<(Seq<Segment>, Nat)>) requires idx <= count && phentsize >= 56 ensures (idx == count) ==> res == Some((Seq::empty(), stack_acc)) decreases count - idx {
    if idx == count { return Some((Seq::empty(), stack_acc)); }
    let base = phoff + (idx * phentsize);
    if base + 56 > file.len() { return None; }
    let (Some(p_type), Some(p_flags), Some(p_offset), Some(p_vaddr), Some(p_filesz), Some(p_memsz)) = (read_u32_le(file, base), read_u32_le(file, base + 4), read_u64_le(file, base + 8), read_u64_le(file, base + 16), read_u64_le(file, base + 32), read_u64_le(file, base + 40)) else { return None; };
    if p_type == 3u32 { return None; }
    if p_type == 2u32 { let (doff, dend) = (p_offset as Nat, (p_offset as Nat) + (p_filesz as Nat)); return if dend <= file.len() && elf_dynamic_table_clean(file, doff, dend) { parse_elf_phdrs(file, phoff, phentsize, idx + 1, count, stack_acc) } else { None }; }
    if p_type == 0x6474_e551u32 { return if (p_flags & PF_X) != 0u32 { None } else { parse_elf_phdrs(file, phoff, phentsize, idx + 1, count, if p_memsz > 0u64 { p_memsz as Nat } else { stack_acc }) }; }
    if p_type != 1u32 || p_memsz == 0u64 { return parse_elf_phdrs(file, phoff, phentsize, idx + 1, count, stack_acc); }
    let Some(perm) = decode_elf_perm(p_flags) else { return None; };
    let (foff, fsz, msz) = (p_offset as Nat, p_filesz as Nat, p_memsz as Nat);
    if fsz > msz || foff + fsz > file.len() || (p_vaddr as Nat) + msz > (u64::MAX as Nat) || (p_vaddr & 0xfffu64) != (p_offset & 0xfffu64) { None }
    else { match parse_elf_phdrs(file, phoff, phentsize, idx + 1, count, stack_acc) { Some((r, s)) => Some((Seq::from([Segment { vaddr: p_vaddr, mem_size: p_memsz, bytes: file[foff..foff + fsz] ++ Seq::filled((msz - fsz) as Nat, 0u8), perm }]) ++ r, s)), None => None } }
}
/// Parses `.symtab` entries `[idx..count)`, requiring every non-local named symbol to be defined.
pub open(pub) ghost fn parse_elf_syms(file: Seq<u8>, sym_off: Nat, str_off: Nat, str_end: Nat, idx: Nat, count: Nat) -> (res: Option<Seq<Symbol>>) requires idx <= count && count <= (u32::MAX as Nat) + 1 && str_off <= str_end && str_end <= file.len() ensures (idx == count) ==> res == Some(Seq::empty()) decreases count - idx {
    if idx == count { return Some(Seq::empty()); }
    let base = sym_off + (idx * 24);
    if base + 24 > file.len() { return None; }
    if idx == 0 { return parse_elf_syms(file, sym_off, str_off, str_end, 1, count); }
    let (Some(st_name), Some(st_shndx), Some(st_value), Some(st_size)) = (read_u32_le(file, base), read_u16_le(file, base + 6), read_u64_le(file, base + 8), read_u64_le(file, base + 16)) else { return None; };
    let (st_info, name_pos) = (file[base + 4], str_off + (st_name as Nat));
    if name_pos > str_end { return None; }
    let Some(name) = read_cstr_bounded(file, name_pos, str_end) else { return None; };
    if st_shndx == 0u16 && (st_info >> 4u32) != 0u8 && name.len() > 0 { None } else { match parse_elf_syms(file, sym_off, str_off, str_end, idx + 1, count) { Some(r) => Some(Seq::from([Symbol { id: SymId(u32::narrow(idx)), name, vaddr: st_value, size: st_size, defined: st_shndx != 0u16 }]) ++ r), None => None } }
}
/// Scans ELF64 section headers `[idx..shnum)`, refusing init/fini arrays (`14..=16`) and relocations (`4, 9, 11, 19`).
pub open(pub) ghost fn scan_elf_shdrs(file: Seq<u8>, shoff: Nat, shentsize: Nat, shnum: Nat, idx: Nat) -> (res: Option<Seq<Symbol>>) requires idx <= shnum && shentsize >= 64 ensures (idx == shnum) ==> res == Some(Seq::empty()) decreases shnum - idx {
    if idx == shnum { return Some(Seq::empty()); }
    let base = shoff + (idx * shentsize);
    if base + 64 > file.len() { return None; }
    let (Some(sh_type), Some(sh_link), Some(sh_offset), Some(sh_size), Some(sh_entsize)) = (read_u32_le(file, base + 4), read_u32_le(file, base + 40), read_u64_le(file, base + 24), read_u64_le(file, base + 32), read_u64_le(file, base + 56)) else { return None; };
    if (sh_type == 14u32 || sh_type == 15u32 || sh_type == 16u32 || sh_type == 4u32 || sh_type == 9u32 || sh_type == 19u32 || sh_type == 11u32) && sh_size != 0u64 { return None; }
    if sh_type == 6u32 && sh_size != 0u64 { let (doff, dend) = (sh_offset as Nat, (sh_offset as Nat) + (sh_size as Nat)); if dend > file.len() || !elf_dynamic_table_clean(file, doff, dend) { return None; } }
    let Some(tail) = scan_elf_shdrs(file, shoff, shentsize, shnum, idx + 1) else { return None; };
    if sh_type != 2u32 || sh_size == 0u64 { return Some(tail); }
    let str_sh = shoff + ((sh_link as Nat) * shentsize);
    if sh_entsize != 24u64 || ((sh_size as Nat) % 24) != 0 || (sh_link as Nat) >= shnum || str_sh + 64 > file.len() { return None; }
    let (Some(so_u), Some(ss_u)) = (read_u64_le(file, str_sh + 24), read_u64_le(file, str_sh + 32)) else { return None; };
    let (str_off, str_end, cnt) = (so_u as Nat, (so_u as Nat) + (ss_u as Nat), (sh_size as Nat) / 24);
    if str_end > file.len() || cnt > (u32::MAX as Nat) + 1 { None } else { match parse_elf_syms(file, sh_offset as Nat, str_off, str_end, 0, cnt) { Some(syms) => Some(syms ++ tail), None => None } }
}
/// Parses a static Linux `ET_EXEC` ELF64 file, returning `None` on dynamic/init-hook features.
pub open(pub) ghost fn parse_elf64(file: Seq<u8>) -> (res: Option<ElfParsed>) ensures match res { Some(p) => has_elf64_le_ident(file) && (p.machine == EM_AARCH64 || p.machine == EM_X86_64) && p.segments.len() > 0 && p.stack_bytes > 0, None => true } {
    if !has_elf64_le_ident(file) || file.len() < 64 { return None; }
    let (Some(e_type), Some(e_machine), Some(e_version), Some(e_entry), Some(e_phoff), Some(e_shoff)) = (read_u16_le(file, 16), read_u16_le(file, 18), read_u32_le(file, 20), read_u64_le(file, 24), read_u64_le(file, 32), read_u64_le(file, 40)) else { return None; };
    let (Some(e_ehsize), Some(e_phentsize), Some(e_phnum), Some(e_shentsize), Some(e_shnum)) = (read_u16_le(file, 52), read_u16_le(file, 54), read_u16_le(file, 56), read_u16_le(file, 58), read_u16_le(file, 60)) else { return None; };
    if e_type != ET_EXEC || e_version != 1u32 || (e_ehsize as Nat) < 64 || e_phnum == 0u16 || (e_machine != EM_AARCH64 && e_machine != EM_X86_64) || (e_phentsize as Nat) < 56 { return None; }
    let Some((segments, stack_bytes)) = parse_elf_phdrs(file, e_phoff as Nat, e_phentsize as Nat, 0, e_phnum as Nat, DEFAULT_LINUX_STACK_BYTES as Nat) else { return None; };
    if segments.len() == 0 || stack_bytes == 0 { return None; }
    let symbols = if e_shnum == 0u16 { Seq::empty() } else if (e_shentsize as Nat) < 64 { return None; } else { let Some(syms) = scan_elf_shdrs(file, e_shoff as Nat, e_shentsize as Nat, e_shnum as Nat, 0) else { return None; }; syms };
    Some(ElfParsed { machine: e_machine, entry: e_entry, stack_bytes, segments, symbols })
}
/// ELF segments with simultaneous write and execute permissions (`PF_W | PF_X`) are always rejected.
pub law elf_rejects_wx_segment(flags: u32) requires ((flags & (PF_W | PF_X)) == (PF_W | PF_X)) ensures decode_elf_perm(flags) == None by crush([decode_elf_perm]);
