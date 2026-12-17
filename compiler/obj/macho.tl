//! Untrusted Mach-O 64 relocatable object (`MH_OBJECT`) and macOS executable (`MH_EXECUTE`) writer
//! with `LC_DYLD_CHAINED_FIXUPS` and `/usr/lib/libSystem.B.dylib` (`compiler/obj/macho.tl`).:
//!
//! - Writes untrusted 64-bit little-endian Mach-O relocatable objects (`MH_OBJECT`) for AArch64
//!   (`CPU_TYPE_ARM64`) and x86-64 (`CPU_TYPE_X86_64`), including presentation-only site-to-span
//!   debug metadata outside the trusted `Image`.
//! - Writes macOS `MH_EXECUTE` executables containing `__PAGEZERO` (`initprot = 0`), `__TEXT`
//!   (`RX`), `__DATA_CONST`/`__DATA` (`RW`), `__LINKEDIT`, `LC_MAIN` (with `stacksize` set to the
//!   image's certified stack request `S`), `LC_LOAD_DYLIB` solely for
//!   `/usr/lib/libSystem.B.dylib`, `LC_SYMTAB`, and `LC_DYLD_CHAINED_FIXUPS` (`DYLD_CHAINED_PTR_64`
//!   / `DYLD_CHAINED_PTR_64_OFFSET` 4-byte-strided chains matching `tcb::spec::obj::macho::walk_chained_page`).
//! - Emits ZERO unauthorized dylibs, ZERO `LC_ROUTINES_64`, and ZERO `__mod_init_func` /
//!   `__init_offsets` sections so `tcb::spec::obj::macho::parse_macho64` and `tl-replay --check-exe`
//!   accept the shipped file directly.
//! - Ad-hoc code signature (`LC_CODE_SIGNATURE` in `__LINKEDIT`) sits outside the loadable image.

use crate::elf::{
    DebugSiteSpan, ObjErr, ObjRelocEntry, ObjSection, ObjSectionKind, ObjSymBind, ObjSymKind,
    ObjSymbol, RelocObject, a64_ldr_scale_at, a64_reloc_to_tcb, align_up_u64_checked,
    encode_debug_sites, ext_sym_name, fun_sym_name, is_pow2_u64, pad_a64_nops_16, pad_x64_nops_16,
    pad_zeros_to_align, pad_zeros_to_len, push_u16_le, push_u32_le, push_u64_le, write_u32_le_at,
    write_u64_le_at, x64_reloc_to_tcb,
};
use derive::copy::derive;
use door::types::{ObjHash, SymId};
use ir::dialect::{ExternId, FunId};
use ir::fun::Callee;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{i8, i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use machine::a64::emit::{A64RelocKind, EmittedFun as A64EmittedFun};
use machine::x64::emit::{EmittedFun as X64EmittedFun, X64RelocKind};
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::Hash;
use std::tools::blake3;
use tcb::spec::obj::image::{EXT_STUB_BASE, ObjArch, ObjOs, ranges_disjoint, target_page_size};
use tcb::spec::obj::macho::{
    CPU_TYPE_ARM64, CPU_TYPE_X86_64, DEFAULT_MACOS_STACK_BYTES, MH_EXECUTE, MH_MAGIC_64,
    VM_PROT_EXECUTE, VM_PROT_READ, VM_PROT_WRITE, decode_macho_perm,
};
use tcb::spec::obj::reloc::{RelocKind, SegPerm};

// ---- Mach-O 64 Format & Chained-Fixups Constants (`tcb/spec/obj/macho.tl`, `<mach-o/loader.h>`) -----

/// Relocatable Mach-O object file type (`MH_OBJECT = 1`).
pub const MH_OBJECT: u32 = 1u32;

/// Mach-O header flag: no undefined references (`MH_NOUNDEFS`).
pub const MH_NOUNDEFS: u32 = 0x0000_0001u32;

/// Mach-O header flag: input for the dynamic linker (`MH_DYLDLINK`).
pub const MH_DYLDLINK: u32 = 0x0000_0004u32;

/// Mach-O header flag: position-independent executable (`MH_PIE`, required for ASLR slide).
pub const MH_PIE: u32 = 0x0020_0000u32;

/// ARM64 CPU subtype (`CPU_SUBTYPE_ARM64_ALL`).
pub const CPU_SUBTYPE_ARM64_ALL: u32 = 0u32;

/// x86-64 CPU subtype (`CPU_SUBTYPE_X86_64_ALL`).
pub const CPU_SUBTYPE_X86_64_ALL: u32 = 3u32;

/// Load command `LC_SYMTAB` (`0x02`).
pub const LC_SYMTAB: u32 = 0x02u32;

/// Load command `LC_DYSYMTAB` (`0x0b`).
pub const LC_DYSYMTAB: u32 = 0x0bu32;

/// Load command `LC_LOAD_DYLIB` (`0x0c`).
pub const LC_LOAD_DYLIB: u32 = 0x0cu32;

/// Load command `LC_LOAD_DYLINKER` (`0x0e`).
pub const LC_LOAD_DYLINKER: u32 = 0x0eu32;

/// Load command `LC_SEGMENT_64` (`0x19`).
pub const LC_SEGMENT_64: u32 = 0x19u32;

/// Load command `LC_CODE_SIGNATURE` (`0x1d`, outside loadable image).
pub const LC_CODE_SIGNATURE: u32 = 0x1du32;

/// Load command `LC_MAIN` (`0x8000_0028`, carries `entryoff` and `stacksize`).
pub const LC_MAIN: u32 = 0x8000_0028u32;

/// Load command `LC_DYLD_CHAINED_FIXUPS` (`0x8000_0034`).
pub const LC_DYLD_CHAINED_FIXUPS: u32 = 0x8000_0034u32;

/// Chained fixup pointer format `DYLD_CHAINED_PTR_64` (`2`, absolute unslid target).
pub const DYLD_CHAINED_PTR_64: u16 = 2u16;

/// Chained fixup pointer format `DYLD_CHAINED_PTR_64_OFFSET` (`6`, offset from `__TEXT` base).
pub const DYLD_CHAINED_PTR_64_OFFSET: u16 = 6u16;

/// Chained fixup import format `DYLD_CHAINED_IMPORT` (`1`, 32-bit import words).
pub const DYLD_CHAINED_IMPORT: u32 = 1u32;

/// Sentinel page-start offset indicating a page contains zero chained fixups (`0xffff`).
pub const DYLD_CHAINED_PTR_START_NONE: u16 = 0xffffu16;

/// Sole permitted macOS dynamic library path enforced by `tcb::spec::obj::macho`.
pub const MACOS_LIBSYSTEM_PATH: &'static str = "/usr/lib/libSystem.B.dylib";

/// Default macOS dynamic linker path for `LC_LOAD_DYLINKER`.
pub const MACOS_DYLD_PATH: &'static str = "/usr/lib/dyld";

/// Standard 4 GiB `__PAGEZERO` ceiling / `__TEXT` unslid virtual base (`0x1_0000_0000`).
pub const MACOS_TEXT_BASE_VADDR: u64 = 0x1_0000_0000u64;

/// Size in bytes of `mach_header_64` (`32`).
pub const MACHO_HEADER_64_SIZE: u64 = 32u64;

/// Size in bytes of `segment_command_64` (`72`).
pub const MACHO_SEGMENT_64_SIZE: u64 = 72u64;

/// Size in bytes of `section_64` (`80`).
pub const MACHO_SECTION_64_SIZE: u64 = 80u64;

/// Size in bytes of `nlist_64` (`16`).
pub const MACHO_NLIST_64_SIZE: u64 = 16u64;

/// Maximum 12-bit chain `next` stride count in 4-byte steps (`4095`).
pub const MAX_CHAINED_NEXT_STEPS: u16 = 0x0fffu16;

/// Maximum 36-bit target offset representable in a `DYLD_CHAINED_PTR_64_OFFSET` rebase slot.
pub const MAX_CHAINED_REBASE_TARGET: u64 = 0x000f_ffff_ffffu64;

/// Maximum 24-bit import ordinal representable in a `DYLD_CHAINED_PTR_64` bind slot.
pub const MAX_CHAINED_BIND_ORDINAL: u32 = 0x00ff_ffffu32;

// ---- Mach-O Chained Fixup & Executable Layout Types -------------------------------------------------

/// Kind of one 64-bit `LC_DYLD_CHAINED_FIXUPS` pointer fixup slot (`tcb/spec/obj/macho.tl`).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum MachoFixupKind {
    /// Internal pointer rebased by `slide + target_vaddr + (high8 << 56)`.
    Rebase64 {
        /// Unslid static target virtual address (or offset from `text_vmaddr` under `PTR_64_OFFSET`).
        target_vaddr: u64,
        /// Optional top-byte tag (`0` for standard data/code pointers).
        high8: u8,
    },
    /// External `libSystem` import bound to symbol `sym` with signed 8-bit addend.
    Bind64 {
        /// Undefined extern symbol identifier in `MachoExecLayout.symbols`.
        sym: SymId,
        /// Signed 8-bit byte addend encoded in bits `31..24`.
        addend: i8,
    },
}

/// One load-time chained fixup site inside a writable `RW` Mach-O segment (`__DATA_CONST`/`__DATA`).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct MachoFixupSite {
    /// Segment index inside `MachoExecLayout.segments` (must have `SegPerm::RW`).
    pub seg_idx: u32,
    /// Byte offset inside that segment (`% 4 == 0`, 8 bytes in bounds).
    pub seg_off: u64,
    /// Unslid virtual address of the 8-byte pointer slot (`seg.vaddr + seg_off`).
    pub vaddr: u64,
    /// Rebase or bind fixup kind.
    pub kind: MachoFixupKind,
}

/// One loadable `LC_SEGMENT_64` segment in a macOS `MH_EXECUTE` layout.
#[derive(Clone, Eq)]
pub struct MachoSegmentSpec {
    /// Mach-O 16-byte segment name (`"__TEXT"`, `"__DATA_CONST"`, `"__DATA"`).
    pub name: String,
    /// Unslid virtual base address (page-aligned: 16 KiB on A64, 4 KiB on X64).
    pub vaddr: u64,
    /// File byte offset.
    pub file_off: u64,
    /// Initialized file byte size (`file_size == bytes.len()`).
    pub file_size: u64,
    /// Total virtual memory size (`file_size <= vm_size`, page-aligned).
    pub vm_size: u64,
    /// Non-WX segment permissions (`RX`, `R`, or `RW`).
    pub perm: SegPerm,
    /// Initialized segment bytes.
    pub bytes: Vec<u8>,
}

impl Drop for MachoSegmentSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MachoSegmentSpec {
            name,
            vaddr: _,
            file_off: _,
            file_size: _,
            vm_size: _,
            perm: _,
            bytes,
        } = self;
        let _ = (name, bytes);
    }
}

/// Complete layout for a macOS `MH_EXECUTE` binary emitted by `write_macho64_exec`.
#[derive(Clone, Eq)]
pub struct MachoExecLayout {
    /// Target CPU architecture (`CPU_TYPE_ARM64` or `CPU_TYPE_X86_64`).
    pub arch: ObjArch,
    /// Unslid virtual base address of `__TEXT` (typically `MACOS_TEXT_BASE_VADDR`).
    pub text_vmaddr: u64,
    /// File/virtual offset of the entry point relative to `text_vmaddr` (`LC_MAIN.entryoff`).
    pub entry_off: u64,
    /// Requested main-thread stack size embedded in `LC_MAIN.stacksize` (`> 0`, default `8 MiB`).
    pub stack_bytes: u64,
    /// Ordered loadable segments (`__TEXT`, `__DATA_CONST`, `__DATA`; excludes `__PAGEZERO`/`__LINKEDIT`).
    pub segments: Vec<MachoSegmentSpec>,
    /// Mach-O `LC_SYMTAB` symbols (defined symbols + undefined `libSystem` imports).
    pub symbols: Vec<ObjSymbol>,
    /// Ordered 64-bit chained fixups targeting `RW` slots in `__DATA_CONST` / `__DATA`.
    pub fixups: Vec<MachoFixupSite>,
    /// Presentation-only `(fun, site) -> SourceSpan` debug records (outside loadable segments).
    pub debug_sites: Vec<DebugSiteSpan>,
}

impl Drop for MachoExecLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MachoExecLayout {
            arch: _,
            text_vmaddr: _,
            entry_off: _,
            stack_bytes: _,
            segments,
            symbols,
            fixups,
            debug_sites,
        } = self;
        let _ = (segments, symbols, fixups, debug_sites);
    }
}

/// One relocation inside a custom read-only `ExtraSection`.
/// When `sub_sym` is non-empty, emits a 32-bit `ARM64_RELOC_SUBTRACTOR` (`sub_sym`) +
/// `ARM64_RELOC_UNSIGNED` (`target_sym`) pair with signed 32-bit `addend` stored in the
/// 4-byte slot at `offset` (PIE/ASLR-safe inside read-only `__TEXT` sections).
/// When `sub_sym` is empty, emits a 64-bit `ARM64_RELOC_UNSIGNED` (`target_sym`) relocation
/// with 64-bit `addend` stored in the 8-byte slot at `offset`.
#[derive(Clone, Eq)]
pub struct ExtraSectionReloc {
    pub offset: u64,
    pub target_sym: String,
    pub sub_sym: String,
    pub addend: i64,
}

impl Drop for ExtraSectionReloc {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExtraSectionReloc {
            offset: _,
            target_sym,
            sub_sym,
            addend: _,
        } = self;
        let _ = (target_sym, sub_sym);
    }
}

/// Generic user-supplied read-only Mach-O metadata section emitted into `MH_OBJECT` alongside
/// automatic boundary symbols `__tl_sect_<sectname>_start` and `__tl_sect_<sectname>_end`.
#[derive(Clone, Eq)]
pub struct ExtraSection {
    pub segname: String,
    pub sectname: String,
    pub align_log2: u32,
    pub bytes: Vec<u8>,
    pub relocs: Vec<ExtraSectionReloc>,
}

impl Drop for ExtraSection {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExtraSection {
            segname,
            sectname,
            align_log2: _,
            bytes,
            relocs,
        } = self;
        let _ = (segname, sectname, bytes, relocs);
    }
}

/// Encoded `LC_DYLD_CHAINED_FIXUPS` payload written into `__LINKEDIT` alongside the encoded 64-bit
/// chain words patched into writable data segments.
#[derive(Clone, Eq)]
pub struct ChainedFixupsPayload {
    /// Serialized `dyld_chained_fixups_header`, `starts_in_image`, imports table, and symbol pool.
    pub linkedit_bytes: Vec<u8>,
    /// Encoded 64-bit chained pointer words `(seg_idx, seg_off, raw_u64)` to patch into `RW` segments.
    pub patched_slots: Vec<(u32, u64, u64)>,
    /// Pointer format used (`DYLD_CHAINED_PTR_64_OFFSET` or `DYLD_CHAINED_PTR_64`).
    pub ptr_format: u16,
}

impl Drop for ChainedFixupsPayload {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ChainedFixupsPayload {
            linkedit_bytes,
            patched_slots,
            ptr_format: _,
        } = self;
        let _ = (linkedit_bytes, patched_slots);
    }
}

// ---- Ghost Validity Specification (`tcb/spec/obj/macho.tl` Alignment) -------------------------------

/// Ghost validity predicate for `MachoExecLayout`: page-aligned (`16 KiB` on A64, `4 KiB` on X64),
/// pairwise disjoint non-WX segments below `EXT_STUB_BASE`, entry inside `RX`, positive
/// `stack_bytes`, and every fixup targeting a 4-byte-aligned 8-byte slot inside an `RW` segment.
pub open(pub) ghost fn macho_exec_layout_valid(layout: &MachoExecLayout) -> Prop {
    let pg = target_page_size(layout.arch, ObjOs::MacOs) as Nat;
    let segs = layout.segments.view();
    let fxs = layout.fixups.view();
    segs.len() > 0
        && layout.stack_bytes > 0u64
        && (layout.text_vmaddr as Nat) + (layout.entry_off as Nat) <= (u64::MAX as Nat)
        && (layout.arch != ObjArch::A64 || (((layout.text_vmaddr as Nat) + (layout.entry_off as Nat)) % 4) == 0)
        && forall i in 0..segs.len() {
            let s = segs.index_at(i);
            s.vm_size > 0u64
                && s.file_size <= s.vm_size
                && (s.file_size as Nat) == s.bytes.view().len()
                && ((s.vaddr as Nat) % pg) == 0
                && (s.vaddr as Nat) + (s.vm_size as Nat) <= (EXT_STUB_BASE as Nat)
        }
        && forall i in 0..segs.len(), j in 0..segs.len() {
            i == j
                || ranges_disjoint(
                    segs.index_at(i).vaddr as Nat,
                    segs.index_at(i).vm_size as Nat,
                    segs.index_at(j).vaddr as Nat,
                    segs.index_at(j).vm_size as Nat,
                )
        }
        && exists i in 0..segs.len() {
            let s = segs.index_at(i);
            let entry_va: Nat = (layout.text_vmaddr as Nat) + (layout.entry_off as Nat);
            s.perm == SegPerm::RX
                && (s.vaddr as Nat) <= entry_va
                && entry_va + 4 <= (s.vaddr as Nat) + (s.vm_size as Nat)
        }
        && forall f in 0..fxs.len() {
            let fx = fxs.index_at(f);
            (fx.seg_idx as Nat) < segs.len()
                && (fx.seg_off & 3u64) == 0u64
                && segs.index_at(fx.seg_idx as Nat).perm == SegPerm::RW
                && (fx.seg_off as Nat) + 8 <= (segs.index_at(fx.seg_idx as Nat).vm_size as Nat)
                && (fx.vaddr as Nat) == (segs.index_at(fx.seg_idx as Nat).vaddr as Nat) + (fx.seg_off as Nat)
        }
}

// ---- Normative Encoding Helpers (`VM_PROT_*`, `cputype`, Chained Fixup Words) -----------------------

/// Maps target `ObjArch` to its Mach-O `cputype` (`CPU_TYPE_ARM64` or `CPU_TYPE_X86_64`).
pub open(pub) fn macho_cpu_type(arch: ObjArch) -> (ct: u32)
    ensures ct == CPU_TYPE_ARM64 || ct == CPU_TYPE_X86_64
{
    match arch {
        ObjArch::A64 => CPU_TYPE_ARM64,
        ObjArch::X64 => CPU_TYPE_X86_64,
    }
}

/// Converts `SegPerm` into Mach-O `VM_PROT_*`, guaranteeing `W+X` is never emitted.
pub open(pub) fn macho_perm_prot(perm: SegPerm) -> (prot: u32)
    ensures (prot & VM_PROT_READ) != 0u32
        && (prot & (VM_PROT_WRITE | VM_PROT_EXECUTE)) != (VM_PROT_WRITE | VM_PROT_EXECUTE)
{
    match perm {
        SegPerm::RX => VM_PROT_READ | VM_PROT_EXECUTE,
        SegPerm::R => VM_PROT_READ,
        SegPerm::RW => VM_PROT_READ | VM_PROT_WRITE,
    }
}

/// Encodes one 64-bit `DYLD_CHAINED_PTR_64` / `DYLD_CHAINED_PTR_64_OFFSET` rebase slot word
/// matching `tcb::spec::obj::macho::walk_chained_page` (bit 63 clear, `next` in bits `62..51`,
/// `high8` in bits `50..43`, 36-bit target in bits `35..0`).
pub open(pub) fn encode_chained_rebase64_word(
    target_val: u64,
    high8: u8,
    next_steps: u16,
) -> (r: Result<u64, ObjErr>)
    ensures match r {
        Result::Ok(w) => ((w >> 63u32) & 1u64) == 0u64
            && ((w >> 51u32) & 0xfffu64) == (next_steps as u64)
            && ((w >> 43u32) & 0xffu64) == (high8 as u64)
            && (w & 0x000f_ffff_ffffu64) == target_val,
        Result::Err(e) => e == ObjErr::RelocOutOfRange,
    }
{
    if target_val > MAX_CHAINED_REBASE_TARGET || next_steps > MAX_CHAINED_NEXT_STEPS {
        return Result::Err(ObjErr::RelocOutOfRange);
    }
    let w = target_val | ((high8 as u64) << 43u32) | ((next_steps as u64) << 51u32);
    Result::Ok(w)
}

/// Encodes one 64-bit `DYLD_CHAINED_PTR_64` bind slot word matching
/// `tcb::spec::obj::macho::walk_chained_page` (bit 63 set, `next` in bits `62..51`, signed 8-bit
/// `addend` in bits `31..24`, 24-bit import `ordinal` in bits `23..0`).
pub open(pub) fn encode_chained_bind64_word(
    ordinal: u32,
    addend: i8,
    next_steps: u16,
) -> (r: Result<u64, ObjErr>)
    ensures match r {
        Result::Ok(w) => ((w >> 63u32) & 1u64) == 1u64
            && ((w >> 51u32) & 0xfffu64) == (next_steps as u64)
            && (w & 0x00ff_ffffu64) == (ordinal as u64),
        Result::Err(e) => e == ObjErr::RelocOutOfRange,
    }
{
    if ordinal > MAX_CHAINED_BIND_ORDINAL || next_steps > MAX_CHAINED_NEXT_STEPS {
        return Result::Err(ObjErr::RelocOutOfRange);
    }
    let add_byte: u64 = addend.cast_unsigned() as u64;
    let w = (1u64 << 63u32)
        | ((next_steps as u64) << 51u32)
        | (add_byte << 24u32)
        | (ordinal as u64);
    Result::Ok(w)
}

/// Computes the canonical `ObjHash` (BLAKE3 digest) of serialized Mach-O object bytes.
pub fn macho_obj_hash(bytes: &[u8]) -> (h: ObjHash)
    ensures h == ObjHash::from_digest(blake3::hash(bytes))
{
    ObjHash::from_digest(blake3::hash(bytes))
}

// ---- Internal Mach-O 64 Binary Encoding Helpers -----------------------------------------------------

/// Returns the Mach-O `cpusubtype` for `arch`.
fn macho_cpu_subtype(arch: ObjArch) -> u32 {
    match arch {
        ObjArch::A64 => CPU_SUBTYPE_ARM64_ALL,
        ObjArch::X64 => CPU_SUBTYPE_X86_64_ALL,
    }
}

/// Appends a big-endian `u32` (used for Apple `CodeDirectory` / `SuperBlob` structures in `__LINKEDIT`).
fn push_u32_be(buf: &mut Vec<u8>, v: u32) with Alloc
    ensures buf.len() == old(buf).len() + 4usize
{
    buf.push(u8::truncate(v >> 24u32));
    buf.push(u8::truncate(v >> 16u32));
    buf.push(u8::truncate(v >> 8u32));
    buf.push(u8::truncate(v));
}

/// Appends a fixed 16-byte NUL-padded Mach-O segment or section name into `buf`.
fn push_fixed16(buf: &mut Vec<u8>, name: &[u8]) with Alloc
    ensures buf.len() == old(buf).len() + 16usize
{
    let n = if name.len() < 16usize { name.len() } else { 16usize };
    for i in 0usize..n {
        buf.push(name[i]);
    }
    for _ in n..16usize {
        buf.push(0u8);
    }
}

/// Appends a NUL-terminated string into a Mach-O string/symbol pool and returns its starting offset.
fn macho_strpool_add(pool: &mut Vec<u8>, s: &[u8]) -> (r: Result<u32, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(_) => pool.len() >= old(pool).len() + 1usize,
        Result::Err(_) => true,
    }
{
    if pool.len() > (u32::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let off = u32::narrow(pool.len());
    for i in 0usize..s.len() {
        if s[i] == 0u8 {
            return Result::Err(ObjErr::InvalidLayout);
        }
        pool.push(s[i]);
    }
    pool.push(0u8);
    Result::Ok(off)
}

/// Computes `floor(log2(align))` for a power-of-two `align >= 1`.
fn log2_pow2_u64(align: u64) -> u32 {
    let mut v = align;
    let mut p: u32 = 0u32;
    for _ in 0usize..64usize {
        if v <= 1u64 {
            return p;
        }
        v >>= 1u32;
        p += 1u32;
    }
    p
}

/// Appends a 32-byte `mach_header_64` to `buf`.
fn push_macho_header_64(
    buf: &mut Vec<u8>,
    arch: ObjArch,
    filetype: u32,
    ncmds: u32,
    sizeofcmds: u32,
    flags: u32,
) with Alloc
    ensures buf.len() == old(buf).len() + 32usize
{
    let arch_sub = match &arch {
        ObjArch::A64 => ObjArch::A64,
        ObjArch::X64 => ObjArch::X64,
    };
    push_u32_le(buf, MH_MAGIC_64);
    push_u32_le(buf, macho_cpu_type(arch));
    push_u32_le(buf, macho_cpu_subtype(arch_sub));
    push_u32_le(buf, filetype);
    push_u32_le(buf, ncmds);
    push_u32_le(buf, sizeofcmds);
    push_u32_le(buf, flags);
    push_u32_le(buf, 0u32);
}

/// Appends a 72-byte `segment_command_64` header (excluding trailing `section_64` records).
fn push_segment_command_64(
    buf: &mut Vec<u8>,
    cmdsize: u32,
    segname: &[u8],
    vmaddr: u64,
    vmsize: u64,
    fileoff: u64,
    filesize: u64,
    maxprot: u32,
    initprot: u32,
    nsects: u32,
    flags: u32,
) with Alloc
    ensures buf.len() == old(buf).len() + 72usize
{
    push_u32_le(buf, LC_SEGMENT_64);
    push_u32_le(buf, cmdsize);
    push_fixed16(buf, segname);
    push_u64_le(buf, vmaddr);
    push_u64_le(buf, vmsize);
    push_u64_le(buf, fileoff);
    push_u64_le(buf, filesize);
    push_u32_le(buf, maxprot);
    push_u32_le(buf, initprot);
    push_u32_le(buf, nsects);
    push_u32_le(buf, flags);
}

/// Appends an 80-byte `section_64` descriptor into `buf`.
fn push_section_64(
    buf: &mut Vec<u8>,
    sectname: &[u8],
    segname: &[u8],
    addr: u64,
    size: u64,
    offset: u32,
    align_log2: u32,
    reloff: u32,
    nreloc: u32,
    flags: u32,
) with Alloc
    ensures buf.len() == old(buf).len() + 80usize
{
    push_fixed16(buf, sectname);
    push_fixed16(buf, segname);
    push_u64_le(buf, addr);
    push_u64_le(buf, size);
    push_u32_le(buf, offset);
    push_u32_le(buf, align_log2);
    push_u32_le(buf, reloff);
    push_u32_le(buf, nreloc);
    push_u32_le(buf, flags);
    push_u32_le(buf, 0u32);
    push_u32_le(buf, 0u32);
    push_u32_le(buf, 0u32);
}

/// Appends a 16-byte `nlist_64` symbol table entry into `buf`.
fn push_nlist_64(
    buf: &mut Vec<u8>,
    n_strx: u32,
    n_type: u8,
    n_sect: u8,
    n_desc: u16,
    n_value: u64,
) with Alloc
    ensures buf.len() == old(buf).len() + 16usize
{
    push_u32_le(buf, n_strx);
    buf.push(n_type);
    buf.push(n_sect);
    push_u16_le(buf, n_desc);
    push_u64_le(buf, n_value);
}

/// Maps `(arch, RelocKind)` to Mach-O `relocation_info` `(r_type, r_pcrel, r_length)` fields.
fn macho_reloc_encoding(arch: ObjArch, kind: RelocKind) -> (r: Result<(u32, u32, u32), ObjErr>) {
    match (arch, kind) {
        (ObjArch::A64, RelocKind::Abs64) => Result::Ok((0u32, 0u32, 3u32)),
        (ObjArch::A64, RelocKind::A64Call26) => Result::Ok((2u32, 1u32, 2u32)),
        (ObjArch::A64, RelocKind::A64AdrpHi21) => Result::Ok((3u32, 1u32, 2u32)),
        (ObjArch::A64, RelocKind::A64AddLo12) => Result::Ok((4u32, 0u32, 2u32)),
        (ObjArch::A64, RelocKind::A64LdrLo12(s)) => {
            if s <= 3u8 {
                Result::Ok((4u32, 0u32, 2u32))
            } else {
                Result::Err(ObjErr::UnsupportedReloc)
            }
        }
        (ObjArch::X64, RelocKind::Abs64) => Result::Ok((0u32, 0u32, 3u32)),
        (ObjArch::X64, RelocKind::X64Pc32) => Result::Ok((1u32, 1u32, 2u32)),
        (ObjArch::X64, RelocKind::X64Plt32) => Result::Ok((2u32, 1u32, 2u32)),
        _ => Result::Err(ObjErr::UnsupportedReloc),
    }
}

/// Returns `true` when an ARM64 Mach-O relocation requires a preceding `ARM64_RELOC_ADDEND`
/// (`r_type = 10`) entry carrying its signed 24-bit byte addend.
fn macho_needs_arm64_addend(arch: ObjArch, kind: RelocKind, addend: i64) -> bool {
    if arch != ObjArch::A64 || addend == 0i64 {
        return false;
    }
    match kind {
        RelocKind::A64AdrpHi21 | RelocKind::A64AddLo12 | RelocKind::A64LdrLo12(_) => true,
        _ => false,
    }
}

/// Resolves or appends a callee symbol in O(1) via `fid_to_sym` / `ext_to_sym` maps.
fn resolve_or_add_macho_callee(
    symbols: &mut Vec<ObjSymbol>,
    fid_to_sym: &mut HashMap<u64, u32>,
    ext_to_sym: &mut HashMap<u64, u32>,
    ext_names: &[String],
    target: Callee,
) -> (r: Result<SymId, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(_) => symbols.len() >= old(symbols).len(),
        Result::Err(_) => true,
    }
{
    match target {
        Callee::Direct(fid) => {
            if let Option::Some(sidx) = fid_to_sym.get(&fid.0) {
                return Result::Ok(SymId(*sidx));
            }
            if symbols.len() > (u32::MAX as usize) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let sid_raw = u32::narrow(symbols.len());
            let sid = SymId(sid_raw);
            let mut name = String::from_str("_");
            let base = fun_sym_name(fid);
            name.push_str(base.as_str());
            symbols.push(ObjSymbol {
                id: sid,
                name,
                section: Option::None,
                offset: 0u64,
                size: 0u64,
                bind: ObjSymBind::Global,
                kind: ObjSymKind::Func,
                defined: false,
                fun_id: Option::Some(fid),
                ext_id: Option::None,
            });
            let _ = fid_to_sym.insert(fid.0, sid_raw);
            Result::Ok(sid)
        }
        Callee::Extern(eid) => {
            if let Option::Some(sidx) = ext_to_sym.get(&eid.0) {
                return Result::Ok(SymId(*sidx));
            }
            if symbols.len() > (u32::MAX as usize) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let sid_raw = u32::narrow(symbols.len());
            let sid = SymId(sid_raw);
            let mut name = String::from_str("_");
            let mut used_custom = false;
            if eid.0 <= (usize::MAX as u64) {
                let eidx = usize::narrow(eid.0);
                if eidx < ext_names.len() && !ext_names[eidx].is_empty() {
                    name.push_str(ext_names[eidx].as_str());
                    used_custom = true;
                }
            }
            if !used_custom {
                let base = ext_sym_name(eid);
                name.push_str(base.as_str());
            }
            symbols.push(ObjSymbol {
                id: sid,
                name,
                section: Option::None,
                offset: 0u64,
                size: 0u64,
                bind: ObjSymBind::Global,
                kind: ObjSymKind::Extern,
                defined: false,
                fun_id: Option::None,
                ext_id: Option::Some(eid),
            });
            let _ = ext_to_sym.insert(eid.0, sid_raw);
            Result::Ok(sid)
        }
    }
}

/// Builds a minimal ad-hoc `LC_CODE_SIGNATURE` SuperBlob (`CSMAGIC_EMBEDDED_SIGNATURE`) placed in
/// `__LINKEDIT` outside the loadable `Image`.
fn build_adhoc_code_signature(code_limit: u32, ident: &[u8]) -> (blob: Vec<u8>) with Alloc
    ensures blob.len() >= 20usize
{
    // CodeDirectory (v0x20400, ad-hoc flag 0x0002, SHA-256 hashType = 2, hashSize = 32, 0 pages).
    let cd_hdr_len: u32 = 44u32;
    let ident_len: u32 = u32::truncate(ident.len()) + 1u32;
    let cd_total_len: u32 = cd_hdr_len + ident_len;
    // SuperBlob header (12 bytes) + 1 BlobIndex (8 bytes) = 20 bytes.
    let sb_hdr_len: u32 = 20u32;
    let sb_total_len: u32 = sb_hdr_len + cd_total_len;

    let mut out: Vec<u8> = Vec::with_capacity(sb_total_len as usize);
    // SuperBlob: magic = 0xfade0cc0, length, count = 1
    push_u32_be(&mut out, 0xfade_0cc0u32);
    push_u32_be(&mut out, sb_total_len);
    push_u32_be(&mut out, 1u32);
    // BlobIndex[0]: type = CSSLOT_CODEDIRECTORY (0), offset = 20
    push_u32_be(&mut out, 0u32);
    push_u32_be(&mut out, sb_hdr_len);

    // CodeDirectory: magic = 0xfade0c02, length, version = 0x20400, flags = 0x2 (adhoc)
    push_u32_be(&mut out, 0xfade_0c02u32);
    push_u32_be(&mut out, cd_total_len);
    push_u32_be(&mut out, 0x0002_0400u32);
    push_u32_be(&mut out, 0x0000_0002u32);
    // hashOffset = cd_total_len, identOffset = 44, nSpecialSlots = 0, nCodeSlots = 0
    push_u32_be(&mut out, cd_total_len);
    push_u32_be(&mut out, cd_hdr_len);
    push_u32_be(&mut out, 0u32);
    push_u32_be(&mut out, 0u32);
    // codeLimit, hashSize(32), hashType(2), platform(0), pageSize(12), spare2(0)
    push_u32_be(&mut out, code_limit);
    out.push(32u8);
    out.push(2u8);
    out.push(0u8);
    out.push(12u8);
    push_u32_be(&mut out, 0u32);
    // NUL-terminated identifier string
    for i in 0usize..ident.len() {
        out.push(ident[i]);
    }
    out.push(0u8);
    out
}

/// Checks byte equality between `&String` and a static byte slice.
fn string_eq_bytes(s: &String, target: &[u8]) -> bool {
    let bs = s.as_bytes();
    if bs.len() != target.len() {
        return false;
    }
    for i in 0usize..bs.len() {
        if bs[i] != target[i] {
            return false;
        }
    }
    true
}

// ---- Untrusted Mach-O 64 Object & Executable Writers ------------------------------------------------

/// Assembles an untrusted macOS AArch64 `RelocObject` in O(F + R) time from emitted A64 functions,
/// explicit C-ABI function/extern names, optional defined `__const` rodata symbol (bound to
/// `rodata_ext_id` when present), and debug mappings, without double-serializing (`content_hash = ZERO`).
pub fn build_a64_macho_object_full(
    funs: &[A64EmittedFun],
    sym_names: &[String],
    ext_names: &[String],
    rodata: &[u8],
    rodata_sym_name: &str,
    rodata_ext_id: Option<u64>,
    debug_sites: Vec<DebugSiteSpan>,
) -> (r: Result<RelocObject, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(obj) => obj.arch == ObjArch::A64 && obj.os == ObjOs::MacOs,
        Result::Err(_) => true,
    }
{
    if funs.len() == 0usize && rodata.len() == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }

    let mut text_bytes: Vec<u8> = Vec::new();
    let mut symbols: Vec<ObjSymbol> = Vec::new();
    let mut fun_offsets: Vec<u64> = Vec::with_capacity(funs.len());
    let mut fid_to_sym: HashMap<u64, u32> = HashMap::new();
    let mut ext_to_sym: HashMap<u64, u32> = HashMap::new();

    // Validate alignment & uniqueness in O(F) and emit defined Mach-O function symbols with `_` prefix.
    for i in 0usize..funs.len() {
        if (funs[i].code.len() % 4usize) != 0usize {
            return Result::Err(ObjErr::InvalidLayout);
        }
        if fid_to_sym.contains_key(&funs[i].fid.0) {
            return Result::Err(ObjErr::DuplicateFunId(funs[i].fid));
        }
        if i > 0usize {
            pad_a64_nops_16(&mut text_bytes);
        }
        let fun_off = text_bytes.len() as u64;
        fun_offsets.push(fun_off);
        let code_len = funs[i].code.len() as u64;
        text_bytes.extend_from_slice(funs[i].code.as_slice());

        if symbols.len() > (u32::MAX as usize) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let sid_raw = u32::narrow(symbols.len());
        let sid = SymId(sid_raw);
        let mut sym_name = String::from_str("_");
        if i < sym_names.len() && !sym_names[i].is_empty() {
            sym_name.push_str(sym_names[i].as_str());
        } else {
            let base_name = fun_sym_name(funs[i].fid);
            sym_name.push_str(base_name.as_str());
        }
        symbols.push(ObjSymbol {
            id: sid,
            name: sym_name,
            section: Option::Some(0u32),
            offset: fun_off,
            size: code_len,
            bind: ObjSymBind::Global,
            kind: ObjSymKind::Func,
            defined: true,
            fun_id: Option::Some(funs[i].fid),
            ext_id: Option::None,
        });
        let _ = fid_to_sym.insert(funs[i].fid.0, sid_raw);
    }

    // Optional defined `__const` symbol (section 1) bound to `rodata_ext_id` for O(1) rodata relocs.
    if rodata.len() > 0usize && rodata_sym_name.len() > 0usize {
        if symbols.len() > (u32::MAX as usize) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let ro_sid_raw = u32::narrow(symbols.len());
        let ro_sid = SymId(ro_sid_raw);
        let mut ro_name = String::from_str("_");
        ro_name.push_str(rodata_sym_name);
        let ro_ext_opt = match rodata_ext_id {
            Option::Some(rid) => Option::Some(ExternId(rid)),
            Option::None => Option::None,
        };
        symbols.push(ObjSymbol {
            id: ro_sid,
            name: ro_name,
            section: Option::Some(1u32),
            offset: 0u64,
            size: rodata.len() as u64,
            bind: ObjSymBind::Global,
            kind: ObjSymKind::Object,
            defined: true,
            fun_id: Option::None,
            ext_id: ro_ext_opt,
        });
        if let Option::Some(rid) = rodata_ext_id {
            let _ = ext_to_sym.insert(rid, ro_sid_raw);
        }
    }

    let mut relocs: Vec<ObjRelocEntry> = Vec::new();
    for i in 0usize..funs.len() {
        let f = &funs[i];
        let fun_off = fun_offsets[i];
        let f_code_len = f.code.len();
        for ri in 0usize..f.relocs.len() {
            let req = f.relocs[ri];
            let pc_off_u = req.pc_off as usize;
            let width: usize = match req.kind {
                A64RelocKind::Abs64 => 8usize,
                _ => 4usize,
            };
            if pc_off_u > f_code_len || width > (f_code_len - pc_off_u) {
                return Result::Err(ObjErr::SectionBounds);
            }
            let ldr_scale: u8 = match req.kind {
                A64RelocKind::LdrLo12 => a64_ldr_scale_at(f.code.as_slice(), pc_off_u),
                _ => 0u8,
            };
            let tcb_kind = a64_reloc_to_tcb(req.kind, ldr_scale)?;
            let tgt_sym = resolve_or_add_macho_callee(
                &mut symbols,
                &mut fid_to_sym,
                &mut ext_to_sym,
                ext_names,
                req.target,
            )?;
            let sec_off = match fun_off.checked_add(req.pc_off as u64) {
                Option::Some(v) => v,
                Option::None => return Result::Err(ObjErr::SizeOverflow),
            };
            relocs.push(ObjRelocEntry {
                section: 0u32,
                offset: sec_off,
                sym: tgt_sym,
                kind: tcb_kind,
                addend: req.addend as i64,
            });
        }
    }

    let mut sections: Vec<ObjSection> = Vec::new();
    let text_len = text_bytes.len() as u64;
    sections.push(ObjSection {
        name: String::from_str("__text"),
        kind: ObjSectionKind::Text,
        align: 16u64,
        bytes: text_bytes,
        mem_size: text_len,
    });
    if rodata.len() > 0usize {
        let mut ro_vec: Vec<u8> = Vec::with_capacity(rodata.len());
        ro_vec.extend_from_slice(rodata);
        let ro_len = ro_vec.len() as u64;
        sections.push(ObjSection {
            name: String::from_str("__const"),
            kind: ObjSectionKind::Rodata,
            align: 16u64,
            bytes: ro_vec,
            mem_size: ro_len,
        });
    }
    if debug_sites.len() > 0usize {
        let dbg_bytes = encode_debug_sites(debug_sites.as_slice());
        let dbg_len = dbg_bytes.len() as u64;
        sections.push(ObjSection {
            name: String::from_str("__sites"),
            kind: ObjSectionKind::DebugSiteMap,
            align: 8u64,
            bytes: dbg_bytes,
            mem_size: dbg_len,
        });
    }

    Result::Ok(RelocObject {
        arch: ObjArch::A64,
        os: ObjOs::MacOs,
        sections,
        symbols,
        relocs,
        debug_sites,
        content_hash: ObjHash::ZERO,
    })
}

/// Assembles an untrusted macOS AArch64 `RelocObject` from emitted A64 functions with explicit
/// C-ABI symbol names (`sym_names[i]` -> `"_" + sym_names[i]`), constant data, and debug mappings.
pub fn build_a64_macho_object_named(
    funs: &[A64EmittedFun],
    sym_names: &[String],
    rodata: &[u8],
    debug_sites: Vec<DebugSiteSpan>,
) -> (r: Result<RelocObject, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(obj) => obj.arch == ObjArch::A64 && obj.os == ObjOs::MacOs,
        Result::Err(_) => true,
    }
{
    let empty_exts: Vec<String> = Vec::new();
    let mut obj = build_a64_macho_object_full(
        funs,
        sym_names,
        empty_exts.as_slice(),
        rodata,
        "",
        Option::None,
        debug_sites,
    )?;
    let serialized = write_macho64_object(&obj)?;
    obj.content_hash = macho_obj_hash(serialized.as_slice());
    Result::Ok(obj)
}

/// Assembles an untrusted macOS AArch64 `RelocObject` from emitted A64 functions, constant data,
/// and presentation-only `(fun, site) -> SourceSpan` debug mappings.
pub fn build_a64_macho_object(
    funs: &[A64EmittedFun],
    rodata: &[u8],
    debug_sites: Vec<DebugSiteSpan>,
) -> (r: Result<RelocObject, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(obj) => obj.arch == ObjArch::A64 && obj.os == ObjOs::MacOs,
        Result::Err(_) => true,
    }
{
    let empty_names: Vec<String> = Vec::new();
    build_a64_macho_object_named(funs, empty_names.as_slice(), rodata, debug_sites)
}

/// Assembles an untrusted macOS x86-64 `RelocObject` from emitted x86-64 functions, constant data,
/// and presentation-only `(fun, site) -> SourceSpan` debug mappings.
pub fn build_x64_macho_object(
    funs: &[X64EmittedFun],
    rodata: &[u8],
    debug_sites: Vec<DebugSiteSpan>,
) -> (r: Result<RelocObject, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(obj) => obj.arch == ObjArch::X64 && obj.os == ObjOs::MacOs,
        Result::Err(_) => true,
    }
{
    if funs.len() == 0usize && rodata.len() == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }

    let mut text_bytes: Vec<u8> = Vec::new();
    let mut symbols: Vec<ObjSymbol> = Vec::new();
    let mut fun_offsets: Vec<u64> = Vec::with_capacity(funs.len());
    let mut fid_to_sym: HashMap<u64, u32> = HashMap::new();
    let mut ext_to_sym: HashMap<u64, u32> = HashMap::new();
    let empty_exts: Vec<String> = Vec::new();

    for i in 0usize..funs.len() {
        if fid_to_sym.contains_key(&funs[i].fid.0) {
            return Result::Err(ObjErr::DuplicateFunId(funs[i].fid));
        }
        if i > 0usize {
            pad_x64_nops_16(&mut text_bytes);
        }
        let fun_off = text_bytes.len() as u64;
        fun_offsets.push(fun_off);
        let code_len = funs[i].code.len() as u64;
        text_bytes.extend_from_slice(funs[i].code.as_slice());

        if symbols.len() > (u32::MAX as usize) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let sid_raw = u32::narrow(symbols.len());
        let sid = SymId(sid_raw);
        let mut sym_name = String::from_str("_");
        let base_name = fun_sym_name(funs[i].fid);
        sym_name.push_str(base_name.as_str());
        symbols.push(ObjSymbol {
            id: sid,
            name: sym_name,
            section: Option::Some(0u32),
            offset: fun_off,
            size: code_len,
            bind: ObjSymBind::Global,
            kind: ObjSymKind::Func,
            defined: true,
            fun_id: Option::Some(funs[i].fid),
            ext_id: Option::None,
        });
        let _ = fid_to_sym.insert(funs[i].fid.0, sid_raw);
    }

    let mut relocs: Vec<ObjRelocEntry> = Vec::new();
    for i in 0usize..funs.len() {
        let f = &funs[i];
        let fun_off = fun_offsets[i];
        let f_code_len = f.code.len();
        for ri in 0usize..f.relocs.len() {
            let req = f.relocs[ri];
            let pc_off_u = req.pc_off as usize;
            let width: usize = match req.kind {
                X64RelocKind::Abs64 => 8usize,
                _ => 4usize,
            };
            if pc_off_u > f_code_len || width > (f_code_len - pc_off_u) {
                return Result::Err(ObjErr::SectionBounds);
            }
            let tcb_kind = x64_reloc_to_tcb(req.kind)?;
            let tgt_sym = resolve_or_add_macho_callee(
                &mut symbols,
                &mut fid_to_sym,
                &mut ext_to_sym,
                empty_exts.as_slice(),
                req.target,
            )?;
            let sec_off = match fun_off.checked_add(req.pc_off as u64) {
                Option::Some(v) => v,
                Option::None => return Result::Err(ObjErr::SizeOverflow),
            };
            relocs.push(ObjRelocEntry {
                section: 0u32,
                offset: sec_off,
                sym: tgt_sym,
                kind: tcb_kind,
                addend: req.addend as i64,
            });
        }
    }

    let mut sections: Vec<ObjSection> = Vec::new();
    let text_len = text_bytes.len() as u64;
    sections.push(ObjSection {
        name: String::from_str("__text"),
        kind: ObjSectionKind::Text,
        align: 16u64,
        bytes: text_bytes,
        mem_size: text_len,
    });
    if rodata.len() > 0usize {
        let mut ro_vec: Vec<u8> = Vec::with_capacity(rodata.len());
        ro_vec.extend_from_slice(rodata);
        let ro_len = ro_vec.len() as u64;
        sections.push(ObjSection {
            name: String::from_str("__const"),
            kind: ObjSectionKind::Rodata,
            align: 16u64,
            bytes: ro_vec,
            mem_size: ro_len,
        });
    }
    if debug_sites.len() > 0usize {
        let dbg_bytes = encode_debug_sites(debug_sites.as_slice());
        let dbg_len = dbg_bytes.len() as u64;
        sections.push(ObjSection {
            name: String::from_str("__sites"),
            kind: ObjSectionKind::DebugSiteMap,
            align: 8u64,
            bytes: dbg_bytes,
            mem_size: dbg_len,
        });
    }

    let mut obj = RelocObject {
        arch: ObjArch::X64,
        os: ObjOs::MacOs,
        sections,
        symbols,
        relocs,
        debug_sites,
        content_hash: ObjHash::ZERO,
    };
    let serialized = write_macho64_object(&obj)?;
    obj.content_hash = macho_obj_hash(serialized.as_slice());
    Result::Ok(obj)
}

/// Builds the `LC_DYLD_CHAINED_FIXUPS` `__LINKEDIT` tables and 4-byte-strided per-page chain words
/// for all `layout.fixups`.
pub fn encode_chained_fixups(
    layout: &MachoExecLayout,
) -> (r: Result<ChainedFixupsPayload, ObjErr>) with Alloc
    requires macho_exec_layout_valid(layout)
    ensures match r {
        Result::Ok(p) => p.patched_slots.len() == layout.fixups.len()
            && (p.ptr_format == DYLD_CHAINED_PTR_64 || p.ptr_format == DYLD_CHAINED_PTR_64_OFFSET),
        Result::Err(_) => true,
    }
{
    let num_segs = layout.segments.len();
    if num_segs == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }
    let pg = target_page_size(layout.arch, ObjOs::MacOs);

    // Choose `DYLD_CHAINED_PTR_64_OFFSET` when all rebase targets fit as offsets from `text_vmaddr`,
    // otherwise fall back to `DYLD_CHAINED_PTR_64` when all rebase targets fit directly in 36 bits.
    let mut can_use_offset_fmt = true;
    let mut can_use_abs_fmt = true;
    for i in 0usize..layout.fixups.len() {
        match layout.fixups[i].kind {
            MachoFixupKind::Rebase64 { target_vaddr, high8: _ } => {
                if target_vaddr < layout.text_vmaddr
                    || (target_vaddr - layout.text_vmaddr) > MAX_CHAINED_REBASE_TARGET
                {
                    can_use_offset_fmt = false;
                }
                if target_vaddr > MAX_CHAINED_REBASE_TARGET {
                    can_use_abs_fmt = false;
                }
            }
            MachoFixupKind::Bind64 { sym: _, addend: _ } => {}
        }
    }
    let ptr_format: u16 = if can_use_offset_fmt {
        DYLD_CHAINED_PTR_64_OFFSET
    } else if can_use_abs_fmt {
        DYLD_CHAINED_PTR_64
    } else {
        return Result::Err(ObjErr::RelocOutOfRange);
    };

    // Build the deduplicated imports table (`DYLD_CHAINED_IMPORT`) and symbol pool.
    let mut import_syms: Vec<SymId> = Vec::new();
    let mut import_words: Vec<u32> = Vec::new();
    let mut sym_pool: Vec<u8> = Vec::new();
    sym_pool.push(0u8);

    for i in 0usize..layout.fixups.len() {
        match layout.fixups[i].kind {
            MachoFixupKind::Bind64 { sym, addend: _ } => {
                let mut found = false;
                for j in 0usize..import_syms.len() {
                    if import_syms[j] == sym {
                        found = true;
                        break;
                    }
                }
                if !found {
                    // Locate symbol in `layout.symbols`; must be an undefined `libSystem` import.
                    let mut sym_idx_opt: Option<usize> = Option::None;
                    for si in 0usize..layout.symbols.len() {
                        if layout.symbols[si].id == sym {
                            sym_idx_opt = Option::Some(si);
                            break;
                        }
                    }
                    let si = match sym_idx_opt {
                        Option::Some(idx) => idx,
                        Option::None => return Result::Err(ObjErr::MissingSymbol(sym)),
                    };
                    if layout.symbols[si].defined {
                        return Result::Err(ObjErr::InvalidLayout);
                    }
                    if import_syms.len() > (MAX_CHAINED_BIND_ORDINAL as usize) {
                        return Result::Err(ObjErr::RelocOutOfRange);
                    }
                    let name_off = macho_strpool_add(&mut sym_pool, layout.symbols[si].name.as_bytes())?;
                    if name_off > 0x007f_ffffu32 {
                        return Result::Err(ObjErr::SizeOverflow);
                    }
                    // `dyld_chained_import`: bits 7..0 = lib_ordinal (1 = libSystem), bit 8 = weak (0),
                    // bits 31..9 = name_offset (matches `tcb/spec/obj/macho.tl:96`).
                    let imp_w: u32 = (name_off << 9u32) | 1u32;
                    import_syms.push(sym);
                    import_words.push(imp_w);
                }
            }
            MachoFixupKind::Rebase64 { target_vaddr: _, high8: _ } => {}
        }
    }

    // Build `dyld_chained_starts_in_image` and per-segment `dyld_chained_starts_in_segment` blobs,
    // encoding every 4-byte-strided per-page chain word into `patched_slots`.
    let mut patched_slots: Vec<(u32, u64, u64)> = Vec::with_capacity(layout.fixups.len());
    let mut seg_info_blobs: Vec<Vec<u8>> = Vec::with_capacity(num_segs);

    for si in 0usize..num_segs {
        // Collect indices of fixups belonging to segment `si`.
        let mut seg_fxs: Vec<usize> = Vec::new();
        for fi in 0usize..layout.fixups.len() {
            if (layout.fixups[fi].seg_idx as usize) == si {
                seg_fxs.push(fi);
            }
        }
        if seg_fxs.len() == 0usize {
            seg_info_blobs.push(Vec::new());
            continue;
        }

        let seg = &layout.segments[si];
        if seg.perm != SegPerm::RW {
            return Result::Err(ObjErr::InvalidLayout);
        }
        if seg.vaddr < layout.text_vmaddr {
            return Result::Err(ObjErr::InvalidLayout);
        }
        let seg_off_from_text = seg.vaddr - layout.text_vmaddr;

        // Insertion-sort `seg_fxs` by ascending `seg_off` so chains step strictly forward per page.
        for a in 1usize..seg_fxs.len() {
            let mut k = a;
            while k > 0usize && layout.fixups[seg_fxs[k - 1usize]].seg_off > layout.fixups[seg_fxs[k]].seg_off
                decreases k
            {
                seg_fxs.swap(k - 1usize, k);
                k -= 1usize;
            }
        }

        let page_cnt_u64 = match seg.vm_size.checked_add(pg - 1u64) {
            Option::Some(v) => v / pg,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        if page_cnt_u64 > (u16::MAX as u64) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let page_cnt = usize::narrow(page_cnt_u64);
        let mut page_starts: Vec<u16> = Vec::filled(page_cnt, DYLD_CHAINED_PTR_START_NONE);

        for k in 0usize..seg_fxs.len() {
            let fx = layout.fixups[seg_fxs[k]];
            if (fx.seg_off & 3u64) != 0u64 {
                return Result::Err(ObjErr::InvalidLayout);
            }
            let slot_end = match fx.seg_off.checked_add(8u64) {
                Option::Some(v) => v,
                Option::None => return Result::Err(ObjErr::SizeOverflow),
            };
            if slot_end > seg.vm_size {
                return Result::Err(ObjErr::SectionBounds);
            }
            let p_idx = usize::narrow(fx.seg_off / pg);
            let in_page = fx.seg_off % pg;
            if p_idx >= page_cnt || in_page >= 16384u64 {
                return Result::Err(ObjErr::SectionBounds);
            }
            if page_starts[p_idx] == DYLD_CHAINED_PTR_START_NONE {
                page_starts.update(p_idx, |slot| *slot = u16::narrow(in_page));
            }

            // Compute 4-byte-strided `next_steps` to the next fixup on the same page (`0` if tail).
            let next_steps: u16 = if k + 1usize < seg_fxs.len() {
                let next_fx = layout.fixups[seg_fxs[k + 1usize]];
                let next_p_idx = usize::narrow(next_fx.seg_off / pg);
                if next_p_idx == p_idx {
                    if next_fx.seg_off < slot_end {
                        return Result::Err(ObjErr::InvalidLayout);
                    }
                    let delta = next_fx.seg_off - fx.seg_off;
                    let steps_u64 = delta / 4u64;
                    if (delta & 3u64) != 0u64 || steps_u64 > (MAX_CHAINED_NEXT_STEPS as u64) {
                        return Result::Err(ObjErr::RelocOutOfRange);
                    }
                    u16::narrow(steps_u64)
                } else {
                    0u16
                }
            } else {
                0u16
            };

            let raw_word: u64 = match fx.kind {
                MachoFixupKind::Rebase64 { target_vaddr, high8 } => {
                    let encoded_target = if ptr_format == DYLD_CHAINED_PTR_64_OFFSET {
                        target_vaddr - layout.text_vmaddr
                    } else {
                        target_vaddr
                    };
                    encode_chained_rebase64_word(encoded_target, high8, next_steps)?
                }
                MachoFixupKind::Bind64 { sym, addend } => {
                    let mut ord_opt: Option<u32> = Option::None;
                    for oi in 0usize..import_syms.len() {
                        if import_syms[oi] == sym {
                            ord_opt = Option::Some(u32::narrow(oi));
                            break;
                        }
                    }
                    let ordinal = match ord_opt {
                        Option::Some(o) => o,
                        Option::None => return Result::Err(ObjErr::MissingSymbol(sym)),
                    };
                    encode_chained_bind64_word(ordinal, addend, next_steps)?
                }
            };
            patched_slots.push((fx.seg_idx, fx.seg_off, raw_word));
        }

        // Serialize `dyld_chained_starts_in_segment` matching `tcb/spec/obj/macho.tl:119-123`.
        let raw_seg_info_sz = 22u64 + ((page_cnt as u64) * 2u64);
        let seg_info_sz = align_up_u64_checked(raw_seg_info_sz, 4u64)?;
        if seg_info_sz > (u32::MAX as u64) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let mut sblob: Vec<u8> = Vec::with_capacity(usize::narrow(seg_info_sz));
        push_u32_le(&mut sblob, u32::narrow(seg_info_sz));
        push_u16_le(&mut sblob, u16::narrow(pg));
        push_u16_le(&mut sblob, ptr_format);
        push_u64_le(&mut sblob, seg_off_from_text);
        push_u32_le(&mut sblob, 0u32);
        push_u16_le(&mut sblob, u16::narrow(page_cnt));
        for p in 0usize..page_cnt {
            push_u16_le(&mut sblob, page_starts[p]);
        }
        pad_zeros_to_len(&mut sblob, seg_info_sz)?;
        seg_info_blobs.push(sblob);
    }

    // Assemble complete `LC_DYLD_CHAINED_FIXUPS` payload matching `tcb/spec/obj/macho.tl:138-144`.
    let mut linkedit_bytes: Vec<u8> = Vec::new();
    let starts_offset: u32 = 32u32;
    // `dyld_chained_fixups_header` (28 bytes) + 4 bytes alignment padding = 32 bytes.
    push_u32_le(&mut linkedit_bytes, 0u32);
    push_u32_le(&mut linkedit_bytes, starts_offset);
    push_u32_le(&mut linkedit_bytes, 0u32); // imports_offset patched below
    push_u32_le(&mut linkedit_bytes, 0u32); // symbols_offset patched below
    push_u32_le(&mut linkedit_bytes, u32::narrow(import_words.len()));
    push_u32_le(&mut linkedit_bytes, DYLD_CHAINED_IMPORT);
    push_u32_le(&mut linkedit_bytes, 0u32);
    push_u32_le(&mut linkedit_bytes, 0u32);

    // `dyld_chained_starts_in_image`: `seg_count` + `seg_info_offset[seg_count]`.
    if num_segs > (u32::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    push_u32_le(&mut linkedit_bytes, u32::narrow(num_segs));
    let seg_offsets_table_pos = linkedit_bytes.len();
    for _ in 0usize..num_segs {
        push_u32_le(&mut linkedit_bytes, 0u32);
    }
    for si in 0usize..num_segs {
        if seg_info_blobs[si].len() > 0usize {
            let cur_off = pad_zeros_to_align(&mut linkedit_bytes, 4u64)?;
            let rel_to_starts = cur_off - (starts_offset as u64);
            if rel_to_starts > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            write_u32_le_at(
                &mut linkedit_bytes,
                seg_offsets_table_pos + (si * 4usize),
                u32::narrow(rel_to_starts),
            );
            linkedit_bytes.extend_from_slice(seg_info_blobs[si].as_slice());
        }
    }

    // Imports table (4-byte aligned).
    let imports_offset = pad_zeros_to_align(&mut linkedit_bytes, 4u64)?;
    if imports_offset > (u32::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    write_u32_le_at(&mut linkedit_bytes, 8usize, u32::narrow(imports_offset));
    for i in 0usize..import_words.len() {
        push_u32_le(&mut linkedit_bytes, import_words[i]);
    }

    // Symbol pool (padded to 8-byte alignment).
    let symbols_offset = linkedit_bytes.len() as u64;
    if symbols_offset > (u32::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    write_u32_le_at(&mut linkedit_bytes, 12usize, u32::narrow(symbols_offset));
    linkedit_bytes.extend_from_slice(sym_pool.as_slice());
    let _ = pad_zeros_to_align(&mut linkedit_bytes, 8u64)?;

    Result::Ok(ChainedFixupsPayload {
        linkedit_bytes,
        patched_slots,
        ptr_format,
    })
}

/// Returns `name` with a Mach-O leading `_` prepended if it does not already start with `_`.
fn macho_ensure_leading_underscore(name: &str) -> (out: String) with Alloc {
    let bytes = name.as_bytes();
    if bytes.len() > 0usize && bytes[0usize] == 95u8 {
        String::from_str(name)
    } else {
        let mut s = String::with_capacity(bytes.len() + 1usize);
        s.push_str("_");
        s.push_str(name);
        s
    }
}

/// Defines a global `ObjSymKind::Object` symbol at `(sec_idx, offset)`, promoting an existing
/// symbol table entry in-place if one with `name` is already present.
fn macho_define_or_promote_sym(
    symbols: &mut Vec<ObjSymbol>,
    sym_name_to_idx: &mut HashMap<String, u32>,
    next_sym_id: &mut u64,
    name: String,
    sec_idx: u32,
    offset: u64,
) -> Result<u32, ObjErr> with Alloc {
    let existing_opt: Option<u32> = match sym_name_to_idx.get(&name) {
        Option::Some(v) => Option::Some(*v),
        Option::None => Option::None,
    };
    match existing_opt {
        Option::Some(idx) => {
            if idx > 0x00ff_ffffu32 {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let pos = idx as usize;
            symbols.update(pos, |s| {
                s.section = Option::Some(sec_idx);
                s.offset = offset;
                s.size = 0u64;
                s.bind = ObjSymBind::Global;
                s.kind = ObjSymKind::Object;
                s.defined = true;
            });
            Result::Ok(idx)
        }
        Option::None => {
            if symbols.len() > 0x00ff_ffffusize || *next_sym_id > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let idx = u32::narrow(symbols.len());
            let sid = SymId(u32::narrow(*next_sym_id));
            *next_sym_id += 1u64;
            let key = name.clone();
            symbols.push(ObjSymbol {
                id: sid,
                name,
                section: Option::Some(sec_idx),
                offset,
                size: 0u64,
                bind: ObjSymBind::Global,
                kind: ObjSymKind::Object,
                defined: true,
                fun_id: Option::None,
                ext_id: Option::None,
            });
            let _ = sym_name_to_idx.insert(key, idx);
            Result::Ok(idx)
        }
    }
}

/// Resolves a Mach-O symbol by name (prepending `_` if needed) or appends it as an undefined
/// global extern symbol.
fn macho_resolve_or_add_sym(
    symbols: &mut Vec<ObjSymbol>,
    sym_name_to_idx: &mut HashMap<String, u32>,
    next_sym_id: &mut u64,
    raw_name: &str,
) -> Result<u32, ObjErr> with Alloc {
    let mname = macho_ensure_leading_underscore(raw_name);
    let mut existing_opt: Option<u32> = match sym_name_to_idx.get(&mname) {
        Option::Some(v) => Option::Some(*v),
        Option::None => Option::None,
    };
    if existing_opt.is_none() && raw_name.as_bytes().len() > 0usize && raw_name.as_bytes()[0usize] == 95u8 {
        let mut prefixed = String::with_capacity(raw_name.len() + 1usize);
        prefixed.push_str("_");
        prefixed.push_str(raw_name);
        if let Option::Some(v) = sym_name_to_idx.get(&prefixed) {
            existing_opt = Option::Some(*v);
        }
    }
    match existing_opt {
        Option::Some(idx) => {
            if idx > 0x00ff_ffffu32 {
                return Result::Err(ObjErr::SizeOverflow);
            }
            Result::Ok(idx)
        }
        Option::None => {
            if symbols.len() > 0x00ff_ffffusize || *next_sym_id > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let idx = u32::narrow(symbols.len());
            let sid = SymId(u32::narrow(*next_sym_id));
            *next_sym_id += 1u64;
            let key = mname.clone();
            symbols.push(ObjSymbol {
                id: sid,
                name: mname,
                section: Option::None,
                offset: 0u64,
                size: 0u64,
                bind: ObjSymBind::Global,
                kind: ObjSymKind::Extern,
                defined: false,
                fun_id: Option::None,
                ext_id: Option::None,
            });
            let _ = sym_name_to_idx.insert(key, idx);
            Result::Ok(idx)
        }
    }
}

/// Serializes a relocatable `RelocObject` into 64-bit Mach-O `MH_OBJECT` (`.o`) bytes.
pub fn write_macho64_object(obj: &RelocObject) -> (r: Result<Vec<u8>, ObjErr>) with Alloc
    requires obj.os == ObjOs::MacOs
    ensures match r {
        Result::Ok(bytes) => bytes.len() >= (MACHO_HEADER_64_SIZE as usize),
        Result::Err(_) => true,
    }
{
    let empty: Vec<ExtraSection> = Vec::new();
    write_macho64_object_with_extras(obj, empty.as_slice())
}

/// Serializes a relocatable `RelocObject` together with optional generic read-only `ExtraSection`
/// metadata sections into 64-bit Mach-O `MH_OBJECT` (`.o`) bytes.
pub fn write_macho64_object_with_extras(
    obj: &RelocObject,
    extras: &[ExtraSection],
) -> (r: Result<Vec<u8>, ObjErr>) with Alloc
    requires obj.os == ObjOs::MacOs
    ensures match r {
        Result::Ok(bytes) => bytes.len() >= (MACHO_HEADER_64_SIZE as usize),
        Result::Err(_) => true,
    }
{
    let base_secs = obj.sections.len();
    if base_secs == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }
    for i in 0usize..base_secs {
        let s = &obj.sections[i];
        if !is_pow2_u64(s.align) {
            return Result::Err(ObjErr::InvalidAlignment(s.align));
        }
        if (s.bytes.len() as u64) > s.mem_size {
            return Result::Err(ObjErr::SectionBounds);
        }
    }
    let extra_cnt = extras.len();
    if extra_cnt > 0usize
        && (base_secs > 255usize || extra_cnt > 255usize || (base_secs + extra_cnt) > 255usize)
    {
        return Result::Err(ObjErr::SizeOverflow);
    }
    for ei in 0usize..extra_cnt {
        if extras[ei].align_log2 > 16u32 {
            let bad_align: u64 = if extras[ei].align_log2 < 64u32 {
                1u64 << extras[ei].align_log2
            } else {
                0u64
            };
            return Result::Err(ObjErr::InvalidAlignment(bad_align));
        }
    }
    let total_secs = base_secs + extra_cnt;

    let mut sym_id_to_idx: HashMap<u32, u32> = HashMap::new();
    let mut sym_name_to_idx: HashMap<String, u32> = HashMap::new();
    let mut next_sym_id: u64 = 0u64;
    for i in 0usize..obj.symbols.len() {
        let sym = &obj.symbols[i];
        if sym_id_to_idx.contains_key(&sym.id.0) {
            return Result::Err(ObjErr::DuplicateSymbol(sym.id));
        }
        if i > (u32::MAX as usize) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let idx = u32::narrow(i);
        let _ = sym_id_to_idx.insert(sym.id.0, idx);
        if extra_cnt > 0usize {
            let _ = sym_name_to_idx.insert(sym.name.clone(), idx);
            if (sym.id.0 as u64) >= next_sym_id {
                next_sym_id = (sym.id.0 as u64) + 1u64;
            }
        }
        match sym.section {
            Option::Some(si) => {
                if (si as usize) >= base_secs {
                    return Result::Err(ObjErr::SectionBounds);
                }
            }
            Option::None => {
                if sym.defined {
                    return Result::Err(ObjErr::InvalidLayout);
                }
            }
        }
    }

    // When custom extra sections are present, clone the symbol table, define/promote automatic
    // boundary symbols, patch addends into mutable section copies, and encode extra relocations.
    let mut owned_symbols: Vec<ObjSymbol> = Vec::new();
    let mut extra_bytes: Vec<Vec<u8>> = Vec::with_capacity(extra_cnt);
    let mut extra_relocs: Vec<Vec<(u32, u32)>> = Vec::with_capacity(extra_cnt);
    if extra_cnt > 0usize {
        owned_symbols = obj.symbols.clone();
        for ei in 0usize..extra_cnt {
            let sec_idx = u32::narrow(base_secs + ei);
            let mut start_nm = String::from_str("___tl_sect_");
            start_nm.push_str(extras[ei].sectname.as_str());
            start_nm.push_str("_start");
            let _ = macho_define_or_promote_sym(
                &mut owned_symbols,
                &mut sym_name_to_idx,
                &mut next_sym_id,
                start_nm,
                sec_idx,
                0u64,
            )?;
            let mut end_nm = String::from_str("___tl_sect_");
            end_nm.push_str(extras[ei].sectname.as_str());
            end_nm.push_str("_end");
            let _ = macho_define_or_promote_sym(
                &mut owned_symbols,
                &mut sym_name_to_idx,
                &mut next_sym_id,
                end_nm,
                sec_idx,
                extras[ei].bytes.len() as u64,
            )?;
        }
        for ei in 0usize..extra_cnt {
            let mut sec_buf: Vec<u8> = extras[ei].bytes.clone();
            let mut sec_rels: Vec<(u32, u32)> = Vec::new();
            let rels = &extras[ei].relocs;
            for ri in 0usize..rels.len() {
                let er = &rels[ri];
                if er.target_sym.is_empty() {
                    return Result::Err(ObjErr::InvalidLayout);
                }
                if er.offset > (u32::MAX as u64) {
                    return Result::Err(ObjErr::SizeOverflow);
                }
                let tgt_sym_idx = macho_resolve_or_add_sym(
                    &mut owned_symbols,
                    &mut sym_name_to_idx,
                    &mut next_sym_id,
                    er.target_sym.as_str(),
                )?;
                let r_addr = u32::narrow(er.offset);
                if !er.sub_sym.is_empty() {
                    let sub_sym_idx = macho_resolve_or_add_sym(
                        &mut owned_symbols,
                        &mut sym_name_to_idx,
                        &mut next_sym_id,
                        er.sub_sym.as_str(),
                    )?;
                    let end4 = match er.offset.checked_add(4u64) {
                        Option::Some(v) => v,
                        Option::None => return Result::Err(ObjErr::SizeOverflow),
                    };
                    if end4 > (sec_buf.len() as u64) {
                        return Result::Err(ObjErr::SectionBounds);
                    }
                    let off_u = usize::narrow(er.offset);
                    write_u32_le_at(&mut sec_buf, off_u, u32::truncate(er.addend.cast_unsigned()));
                    let sub_r_info: u32 = (sub_sym_idx & 0x00ff_ffffu32)
                        | (0u32 << 24u32)
                        | (2u32 << 25u32)
                        | (1u32 << 27u32)
                        | (1u32 << 28u32);
                    let tgt_r_info: u32 = (tgt_sym_idx & 0x00ff_ffffu32)
                        | (0u32 << 24u32)
                        | (2u32 << 25u32)
                        | (1u32 << 27u32)
                        | (0u32 << 28u32);
                    sec_rels.push((r_addr, sub_r_info));
                    sec_rels.push((r_addr, tgt_r_info));
                } else {
                    let end8 = match er.offset.checked_add(8u64) {
                        Option::Some(v) => v,
                        Option::None => return Result::Err(ObjErr::SizeOverflow),
                    };
                    if end8 > (sec_buf.len() as u64) {
                        return Result::Err(ObjErr::SectionBounds);
                    }
                    let off_u = usize::narrow(er.offset);
                    write_u64_le_at(&mut sec_buf, off_u, er.addend.cast_unsigned());
                    let tgt_r_info: u32 = (tgt_sym_idx & 0x00ff_ffffu32)
                        | (0u32 << 24u32)
                        | (3u32 << 25u32)
                        | (1u32 << 27u32)
                        | (0u32 << 28u32);
                    sec_rels.push((r_addr, tgt_r_info));
                }
            }
            extra_bytes.push(sec_buf);
            extra_relocs.push(sec_rels);
        }
    }
    let syms_slice: &[ObjSymbol] = if extra_cnt > 0usize {
        owned_symbols.as_slice()
    } else {
        obj.symbols.as_slice()
    };

    // Validate base relocations, resolve symbol indices in O(1), and bucket relocations per section.
    let mut rel_sym_indices: Vec<u32> = Vec::with_capacity(obj.relocs.len());
    let mut rel_encs: Vec<(u32, u32, u32)> = Vec::with_capacity(obj.relocs.len());
    let mut sec_reloc_counts: Vec<u32> = Vec::filled(total_secs, 0u32);
    let mut sec_item_counts: Vec<usize> = Vec::filled(base_secs, 0usize);
    for i in 0usize..obj.relocs.len() {
        let rel = obj.relocs[i];
        if (rel.section as usize) >= base_secs {
            return Result::Err(ObjErr::SectionBounds);
        }
        let enc = macho_reloc_encoding(obj.arch, rel.kind)?;
        let sym_idx = match sym_id_to_idx.get(&rel.sym.0) {
            Option::Some(idx) => *idx,
            Option::None => return Result::Err(ObjErr::MissingSymbol(rel.sym)),
        };
        if sym_idx > 0x00ff_ffffu32 {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let needs_addend = macho_needs_arm64_addend(obj.arch, rel.kind, rel.addend);
        if needs_addend && (rel.addend < -8_388_608i64 || rel.addend > 8_388_607i64) {
            return Result::Err(ObjErr::RelocOutOfRange);
        }
        let slots: u32 = if needs_addend { 2u32 } else { 1u32 };
        rel_sym_indices.push(sym_idx);
        rel_encs.push(enc);
        sec_reloc_counts.update(rel.section as usize, |c| *c += slots);
        sec_item_counts.update(rel.section as usize, |c| *c += 1usize);
    }
    for ei in 0usize..extra_cnt {
        if extra_relocs[ei].len() > (u32::MAX as usize) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        let cnt = u32::narrow(extra_relocs[ei].len());
        sec_reloc_counts.update(base_secs + ei, |c| *c = cnt);
    }

    // Build CSR per-section relocation index ranges in O(base_secs + R).
    let mut sec_item_starts: Vec<usize> = Vec::with_capacity(base_secs);
    let mut sec_item_pos: Vec<usize> = Vec::with_capacity(base_secs);
    let mut running_items: usize = 0usize;
    for si in 0usize..base_secs {
        sec_item_starts.push(running_items);
        sec_item_pos.push(running_items);
        running_items += sec_item_counts[si];
    }
    let mut sec_ordered_relocs: Vec<usize> = Vec::filled(obj.relocs.len(), 0usize);
    for ri in 0usize..obj.relocs.len() {
        let si = obj.relocs[ri].section as usize;
        let pos = sec_item_pos[si];
        sec_ordered_relocs.update(pos, |slot| *slot = ri);
        sec_item_pos.update(si, |p| *p += 1usize);
    }

    // Compute load command sizes: 1 `LC_SEGMENT_64` (72 + total_secs * 80) + 1 `LC_SYMTAB` (24).
    let seg_cmd_size_u64 = match (total_secs as u64).checked_mul(MACHO_SECTION_64_SIZE) {
        Option::Some(v) => match MACHO_SEGMENT_64_SIZE.checked_add(v) {
            Option::Some(total) => total,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        },
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };
    let symtab_cmd_size: u64 = 24u64;
    let sizeofcmds_u64 = match seg_cmd_size_u64.checked_add(symtab_cmd_size) {
        Option::Some(v) => v,
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };
    if sizeofcmds_u64 > (u32::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let data_start = match MACHO_HEADER_64_SIZE.checked_add(sizeofcmds_u64) {
        Option::Some(v) => align_up_u64_checked(v, 16u64)?,
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };

    // Lay out section file offsets and virtual offsets within the single MH_OBJECT segment.
    let mut sec_vaddrs: Vec<u64> = Vec::with_capacity(total_secs);
    let mut sec_foffs: Vec<u32> = Vec::with_capacity(total_secs);
    let mut cur_vaddr: u64 = 0u64;
    let mut cur_foff: u64 = data_start;
    for i in 0usize..base_secs {
        let s = &obj.sections[i];
        cur_vaddr = align_up_u64_checked(cur_vaddr, s.align)?;
        sec_vaddrs.push(cur_vaddr);
        if s.kind == ObjSectionKind::Bss {
            sec_foffs.push(0u32);
        } else {
            cur_foff = align_up_u64_checked(cur_foff, s.align)?;
            if cur_foff > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            sec_foffs.push(u32::narrow(cur_foff));
            cur_foff = match cur_foff.checked_add(s.bytes.len() as u64) {
                Option::Some(v) => v,
                Option::None => return Result::Err(ObjErr::SizeOverflow),
            };
        }
        cur_vaddr = match cur_vaddr.checked_add(s.mem_size) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
    }
    for ei in 0usize..extra_cnt {
        let align: u64 = 1u64 << extras[ei].align_log2;
        let byte_len: u64 = extra_bytes[ei].len() as u64;
        cur_vaddr = align_up_u64_checked(cur_vaddr, align)?;
        sec_vaddrs.push(cur_vaddr);
        cur_foff = align_up_u64_checked(cur_foff, align)?;
        if cur_foff > (u32::MAX as u64) {
            return Result::Err(ObjErr::SizeOverflow);
        }
        sec_foffs.push(u32::narrow(cur_foff));
        cur_foff = match cur_foff.checked_add(byte_len) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        cur_vaddr = match cur_vaddr.checked_add(byte_len) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
    }
    let seg_filesize = cur_foff - data_start;
    let seg_vmsize = cur_vaddr;

    // Lay out per-section relocation arrays after section data.
    let mut sec_reloffs: Vec<u32> = Vec::with_capacity(total_secs);
    let mut rel_cursor = align_up_u64_checked(cur_foff, 8u64)?;
    for i in 0usize..total_secs {
        let cnt = sec_reloc_counts[i];
        if cnt == 0u32 {
            sec_reloffs.push(0u32);
        } else {
            if rel_cursor > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            sec_reloffs.push(u32::narrow(rel_cursor));
            let bytes = (cnt as u64) * 8u64;
            rel_cursor = match rel_cursor.checked_add(bytes) {
                Option::Some(v) => v,
                Option::None => return Result::Err(ObjErr::SizeOverflow),
            };
        }
    }

    // Lay out symbol table and string table.
    let symoff = align_up_u64_checked(rel_cursor, 8u64)?;
    let nsyms = syms_slice.len();
    let symtab_bytes = (nsyms as u64) * MACHO_NLIST_64_SIZE;
    let stroff = match symoff.checked_add(symtab_bytes) {
        Option::Some(v) => v,
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };
    let mut strtab: Vec<u8> = Vec::new();
    strtab.push(0u8);
    let mut sym_strxs: Vec<u32> = Vec::with_capacity(nsyms);
    for i in 0usize..nsyms {
        let off = macho_strpool_add(&mut strtab, syms_slice[i].name.as_bytes())?;
        sym_strxs.push(off);
    }
    let strsize = strtab.len() as u64;
    if symoff > (u32::MAX as u64)
        || stroff > (u32::MAX as u64)
        || nsyms > (u32::MAX as usize)
        || strsize > (u32::MAX as u64)
    {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Serialize header + load commands.
    let mut out: Vec<u8> = Vec::new();
    push_macho_header_64(
        &mut out,
        obj.arch,
        MH_OBJECT,
        2u32,
        u32::narrow(sizeofcmds_u64),
        0u32,
    );
    push_segment_command_64(
        &mut out,
        u32::narrow(seg_cmd_size_u64),
        b"",
        0u64,
        seg_vmsize,
        data_start,
        seg_filesize,
        VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE,
        VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE,
        u32::narrow(total_secs),
        0u32,
    );
    for i in 0usize..base_secs {
        let s = &obj.sections[i];
        let (seg_nm, flags): (&[u8], u32) = match s.kind {
            ObjSectionKind::Text => (b"__TEXT", 0x8000_0400u32),
            ObjSectionKind::Rodata => (b"__TEXT", 0u32),
            ObjSectionKind::Data => (b"__DATA", 0u32),
            ObjSectionKind::Bss => (b"__DATA", 1u32),
            ObjSectionKind::DebugSiteMap => (b"__TACTILE", 0u32),
        };
        push_section_64(
            &mut out,
            s.name.as_bytes(),
            seg_nm,
            sec_vaddrs[i],
            s.mem_size,
            sec_foffs[i],
            log2_pow2_u64(s.align),
            sec_reloffs[i],
            sec_reloc_counts[i],
            flags,
        );
    }
    for ei in 0usize..extra_cnt {
        let si = base_secs + ei;
        push_section_64(
            &mut out,
            extras[ei].sectname.as_bytes(),
            extras[ei].segname.as_bytes(),
            sec_vaddrs[si],
            extra_bytes[ei].len() as u64,
            sec_foffs[si],
            extras[ei].align_log2,
            sec_reloffs[si],
            sec_reloc_counts[si],
            0u32,
        );
    }
    // `LC_SYMTAB` (24 bytes)
    push_u32_le(&mut out, LC_SYMTAB);
    push_u32_le(&mut out, 24u32);
    push_u32_le(&mut out, u32::narrow(symoff));
    push_u32_le(&mut out, u32::narrow(nsyms));
    push_u32_le(&mut out, u32::narrow(stroff));
    push_u32_le(&mut out, u32::narrow(strsize));

    // Write section data.
    for i in 0usize..base_secs {
        let s = &obj.sections[i];
        if s.kind != ObjSectionKind::Bss {
            pad_zeros_to_len(&mut out, sec_foffs[i] as u64)?;
            out.extend_from_slice(s.bytes.as_slice());
        }
    }
    for ei in 0usize..extra_cnt {
        let si = base_secs + ei;
        pad_zeros_to_len(&mut out, sec_foffs[si] as u64)?;
        out.extend_from_slice(extra_bytes[ei].as_slice());
    }

    // Write relocation arrays per section in O(base_secs + R), emitting `ARM64_RELOC_ADDEND`
    // (`r_type = 10`) immediately before nonzero-addend `PAGE21`/`PAGEOFF12` relocations.
    for si in 0usize..base_secs {
        if sec_reloc_counts[si] == 0u32 {
            continue;
        }
        pad_zeros_to_len(&mut out, sec_reloffs[si] as u64)?;
        let start = sec_item_starts[si];
        let end = start + sec_item_counts[si];
        for k in start..end {
            let ri = sec_ordered_relocs[k];
            let rel = obj.relocs[ri];
            if rel.offset > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let r_addr = u32::narrow(rel.offset);
            if macho_needs_arm64_addend(obj.arch, rel.kind, rel.addend) {
                let addend_bits: u32 = u32::truncate(rel.addend.cast_unsigned()) & 0x00ff_ffffu32;
                let addend_r_info: u32 = addend_bits | (2u32 << 25u32) | (10u32 << 28u32);
                push_u32_le(&mut out, r_addr);
                push_u32_le(&mut out, addend_r_info);
            }
            let (r_type, r_pcrel, r_len) = rel_encs[ri];
            let r_info: u32 = (rel_sym_indices[ri] & 0x00ff_ffffu32)
                | ((r_pcrel & 1u32) << 24u32)
                | ((r_len & 3u32) << 25u32)
                | (1u32 << 27u32)
                | ((r_type & 0xfu32) << 28u32);
            push_u32_le(&mut out, r_addr);
            push_u32_le(&mut out, r_info);
        }
    }
    for ei in 0usize..extra_cnt {
        let si = base_secs + ei;
        if sec_reloc_counts[si] == 0u32 {
            continue;
        }
        pad_zeros_to_len(&mut out, sec_reloffs[si] as u64)?;
        let erels = &extra_relocs[ei];
        for k in 0usize..erels.len() {
            let (r_addr, r_info) = erels[k];
            push_u32_le(&mut out, r_addr);
            push_u32_le(&mut out, r_info);
        }
    }

    // Write `nlist_64` symbol table and string table.
    pad_zeros_to_len(&mut out, symoff)?;
    for i in 0usize..nsyms {
        let sym = &syms_slice[i];
        let ext_bit: u8 = match sym.bind {
            ObjSymBind::Global => 0x01u8,
            ObjSymBind::Local => 0x00u8,
        };
        let (n_type, n_sect, n_val): (u8, u8, u64) = match sym.section {
            Option::Some(si) => {
                let s_idx = si as usize;
                let va = match sec_vaddrs[s_idx].checked_add(sym.offset) {
                    Option::Some(v) => v,
                    Option::None => return Result::Err(ObjErr::SizeOverflow),
                };
                (0x0eu8 | ext_bit, u8::truncate(s_idx + 1usize), va)
            }
            Option::None => (ext_bit, 0u8, 0u64),
        };
        push_nlist_64(&mut out, sym_strxs[i], n_type, n_sect, 0u16, n_val);
    }
    pad_zeros_to_len(&mut out, stroff)?;
    out.extend_from_slice(strtab.as_slice());
    Result::Ok(out)
}

/// Serializes a linked macOS `MachoExecLayout` into 64-bit Mach-O `MH_EXECUTE` bytes.
///
/// Emits `MH_MAGIC_64` + `MH_EXECUTE` + `MH_PIE`, `__PAGEZERO`, `__TEXT`, `__DATA_CONST`/`__DATA`,
/// `__LINKEDIT`, `LC_MAIN` (`stacksize == layout.stack_bytes`, default `DEFAULT_MACOS_STACK_BYTES`),
/// `LC_LOAD_DYLIB(MACOS_LIBSYSTEM_PATH)`, `LC_SYMTAB`, `LC_DYLD_CHAINED_FIXUPS`, and an ad-hoc
/// `LC_CODE_SIGNATURE` outside the loadable image. Emits ZERO unauthorized dylibs and ZERO
/// `__mod_init_func` / `__init_offsets` sections.
pub fn write_macho64_exec(layout: &MachoExecLayout) -> (r: Result<Vec<u8>, ObjErr>) with Alloc
    requires macho_exec_layout_valid(layout)
    ensures match r {
        Result::Ok(bytes) => bytes.len() >= (MACHO_HEADER_64_SIZE as usize),
        Result::Err(_) => true,
    }
{
    let num_segs = layout.segments.len();
    if num_segs == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }
    let pg = target_page_size(layout.arch, ObjOs::MacOs);
    let stack_bytes = if layout.stack_bytes == 0u64 {
        DEFAULT_MACOS_STACK_BYTES
    } else {
        layout.stack_bytes
    };
    let entry_va = match layout.text_vmaddr.checked_add(layout.entry_off) {
        Option::Some(v) => v,
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };
    if layout.arch == ObjArch::A64 && (entry_va & 3u64) != 0u64 {
        return Result::Err(ObjErr::InvalidLayout);
    }

    // Validate segments, W^X permissions, page alignment, disjointness, `__TEXT` presence, and entry.
    let mut has_text_seg = false;
    let mut entry_in_rx = false;
    let mut max_vm_end: u64 = layout.text_vmaddr;
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        if s.vm_size == 0u64
            || s.file_size > s.vm_size
            || (s.bytes.len() as u64) != s.file_size
            || (s.vaddr % pg) != 0u64
        {
            return Result::Err(ObjErr::InvalidLayout);
        }
        let s_end = match s.vaddr.checked_add(s.vm_size) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        if s_end > EXT_STUB_BASE {
            return Result::Err(ObjErr::SectionBounds);
        }
        if s_end > max_vm_end {
            max_vm_end = s_end;
        }
        for j in 0usize..i {
            let o = &layout.segments[j];
            let o_end = o.vaddr + o.vm_size;
            if !(s_end <= o.vaddr || o_end <= s.vaddr) {
                return Result::Err(ObjErr::InvalidLayout);
            }
        }
        if string_eq_bytes(&s.name, b"__TEXT") && s.vaddr == layout.text_vmaddr {
            has_text_seg = true;
        }
        if s.perm == SegPerm::RX
            && s.vaddr <= entry_va
            && entry_va <= s_end
            && (s_end - entry_va) >= 4u64
        {
            entry_in_rx = true;
        }
    }
    if !has_text_seg || !entry_in_rx {
        return Result::Err(ObjErr::InvalidLayout);
    }

    // Encode `LC_DYLD_CHAINED_FIXUPS` tables and per-slot patched chain words.
    let fixup_payload = encode_chained_fixups(layout)?;

    // Compute load-command sizes (all 8-byte aligned):
    //   1. LC_SEGMENT_64 __PAGEZERO (72)
    //   2..num_segs+1. LC_SEGMENT_64 per loadable segment (72 + 80 = 152 each)
    //   next. LC_SEGMENT_64 __LINKEDIT (72)
    //   LC_DYLD_CHAINED_FIXUPS (16)
    //   LC_SYMTAB (24)
    //   LC_DYSYMTAB (80)
    //   LC_LOAD_DYLINKER (align_up(12 + "/usr/lib/dyld\0".len(), 8) = 32)
    //   LC_MAIN (24)
    //   LC_LOAD_DYLIB (align_up(24 + "/usr/lib/libSystem.B.dylib\0".len(), 8) = 56)
    //   LC_CODE_SIGNATURE (16)
    let pagezero_cmd_sz: u64 = MACHO_SEGMENT_64_SIZE;
    let load_seg_cmd_sz: u64 = MACHO_SEGMENT_64_SIZE + MACHO_SECTION_64_SIZE;
    let linkedit_cmd_sz: u64 = MACHO_SEGMENT_64_SIZE;
    let chained_cmd_sz: u64 = 16u64;
    let symtab_cmd_sz: u64 = 24u64;
    let dysymtab_cmd_sz: u64 = 80u64;
    let dylinker_cmd_sz: u64 = align_up_u64_checked(12u64 + (MACOS_DYLD_PATH.len() as u64) + 1u64, 8u64)?;
    let main_cmd_sz: u64 = 24u64;
    let dylib_cmd_sz: u64 = align_up_u64_checked(24u64 + (MACOS_LIBSYSTEM_PATH.len() as u64) + 1u64, 8u64)?;
    let codesig_cmd_sz: u64 = 16u64;

    if num_segs > ((u32::MAX as usize) - 9usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let ncmds: u32 = u32::narrow(num_segs + 9usize);
    let sizeofcmds: u64 = pagezero_cmd_sz
        + ((num_segs as u64) * load_seg_cmd_sz)
        + linkedit_cmd_sz
        + chained_cmd_sz
        + symtab_cmd_sz
        + dysymtab_cmd_sz
        + dylinker_cmd_sz
        + main_cmd_sz
        + dylib_cmd_sz
        + codesig_cmd_sz;
    let total_hdr_bytes = MACHO_HEADER_64_SIZE + sizeofcmds;
    if sizeofcmds > (u32::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Assign file offsets for all loadable segments so every segment at `vaddr >= text_vmaddr`
    // satisfies `fileoff == vaddr - text_vmaddr` whenever non-overlapping (matching
    // `tcb/spec/obj/macho.tl:122` `parse_chained_segs`).
    let mut seg_file_offs: Vec<u64> = Vec::with_capacity(num_segs);
    let mut file_cursor: u64 = 0u64;
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        let desired_off = if s.vaddr >= layout.text_vmaddr {
            s.vaddr - layout.text_vmaddr
        } else {
            align_up_u64_checked(file_cursor, pg)?
        };
        let placed = if i == 0usize && desired_off == 0u64 {
            // `__TEXT` starts at file offset 0 with the Mach-O header & load commands at `[0..total_hdr_bytes)`.
            0u64
        } else if desired_off >= file_cursor && desired_off >= total_hdr_bytes {
            desired_off
        } else {
            let floor = if file_cursor >= total_hdr_bytes {
                file_cursor
            } else {
                total_hdr_bytes
            };
            align_up_u64_checked(floor, pg)?
        };
        seg_file_offs.push(placed);
        let seg_file_sz = if placed == 0u64 && s.file_size < total_hdr_bytes {
            total_hdr_bytes
        } else {
            s.file_size
        };
        let end_off = match placed.checked_add(seg_file_sz) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        file_cursor = align_up_u64_checked(end_off, pg)?;
    }

    // Build `__LINKEDIT` content: chained fixups, symbol table (`nlist_64`), string table,
    // optional `.tactile.sites` debug records, and ad-hoc `LC_CODE_SIGNATURE`.
    let linkedit_vmaddr = align_up_u64_checked(max_vm_end, pg)?;
    let linkedit_fileoff = file_cursor;

    let mut linkedit: Vec<u8> = Vec::new();
    // 1. Chained fixups
    let fixups_dataoff = linkedit_fileoff;
    let fixups_datasize = fixup_payload.linkedit_bytes.len() as u64;
    linkedit.extend_from_slice(fixup_payload.linkedit_bytes.as_slice());

    // 2. Symbol table (`LC_SYMTAB`) — partition locals, extdefs, undefs for `LC_DYSYMTAB`.
    let symtab_rel = pad_zeros_to_align(&mut linkedit, 8u64)?;
    let symoff = linkedit_fileoff + symtab_rel;
    let mut local_idxs: Vec<usize> = Vec::new();
    let mut extdef_idxs: Vec<usize> = Vec::new();
    let mut undef_idxs: Vec<usize> = Vec::new();
    for i in 0usize..layout.symbols.len() {
        let sym = &layout.symbols[i];
        if !sym.defined {
            undef_idxs.push(i);
        } else if sym.bind == ObjSymBind::Local {
            local_idxs.push(i);
        } else {
            extdef_idxs.push(i);
        }
    }
    if layout.symbols.len() > (u32::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let ilocalsym: u32 = 0u32;
    let nlocalsym: u32 = u32::narrow(local_idxs.len());
    let iextdefsym: u32 = nlocalsym;
    let nextdefsym: u32 = u32::narrow(extdef_idxs.len());
    let iundefsym: u32 = iextdefsym + nextdefsym;
    let nundefsym: u32 = u32::narrow(undef_idxs.len());

    let mut ordered_syms: Vec<usize> = Vec::with_capacity(layout.symbols.len());
    for i in 0usize..local_idxs.len() {
        ordered_syms.push(local_idxs[i]);
    }
    for i in 0usize..extdef_idxs.len() {
        ordered_syms.push(extdef_idxs[i]);
    }
    for i in 0usize..undef_idxs.len() {
        ordered_syms.push(undef_idxs[i]);
    }

    let mut strtab: Vec<u8> = Vec::new();
    strtab.push(0u8);
    for k in 0usize..ordered_syms.len() {
        let sym = &layout.symbols[ordered_syms[k]];
        let strx = macho_strpool_add(&mut strtab, sym.name.as_bytes())?;
        if sym.defined {
            let ext_bit: u8 = if sym.bind == ObjSymBind::Global { 0x01u8 } else { 0x00u8 };
            let (n_sect, n_val): (u8, u64) = match sym.section {
                Option::Some(si) => {
                    let s_idx = si as usize;
                    if s_idx >= num_segs {
                        return Result::Err(ObjErr::SectionBounds);
                    }
                    let va = match layout.segments[s_idx].vaddr.checked_add(sym.offset) {
                        Option::Some(v) => v,
                        Option::None => return Result::Err(ObjErr::SizeOverflow),
                    };
                    (u8::truncate(s_idx + 1usize), va)
                }
                Option::None => (1u8, sym.offset),
            };
            // `0x0e = N_SECT`, matches `tcb/spec/obj/macho.tl:83` `(n_type & 0x0e) == 0x0e`.
            push_nlist_64(&mut linkedit, strx, 0x0eu8 | ext_bit, n_sect, 0u16, n_val);
        } else {
            // `0x01 = N_EXT | N_UNDF`, `n_desc = 1 << 8` (dylib ordinal 1 = libSystem).
            push_nlist_64(&mut linkedit, strx, 0x01u8, 0u8, 0x0100u16, 0u64);
        }
    }
    let nsyms = ordered_syms.len() as u64;

    // 3. String table
    let strtab_rel = pad_zeros_to_align(&mut linkedit, 8u64)?;
    let stroff = linkedit_fileoff + strtab_rel;
    let strsize = strtab.len() as u64;
    linkedit.extend_from_slice(strtab.as_slice());

    // 4. Optional presentation-only debug sites (inside `__LINKEDIT`, outside loadable segments).
    if layout.debug_sites.len() > 0usize {
        let _ = pad_zeros_to_align(&mut linkedit, 8u64)?;
        let dbg_bytes = encode_debug_sites(layout.debug_sites.as_slice());
        linkedit.extend_from_slice(dbg_bytes.as_slice());
    }

    // 5. Ad-hoc `LC_CODE_SIGNATURE` (16-byte aligned).
    let codesig_rel = pad_zeros_to_align(&mut linkedit, 16u64)?;
    let codesig_off = linkedit_fileoff + codesig_rel;
    if codesig_off > (u32::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let codesig_blob = build_adhoc_code_signature(u32::narrow(codesig_off), b"tactile.exe");
    let codesig_size = codesig_blob.len() as u64;
    linkedit.extend_from_slice(codesig_blob.as_slice());

    let linkedit_filesize = linkedit.len() as u64;
    let linkedit_vmsize = align_up_u64_checked(
        if linkedit_filesize == 0u64 { pg } else { linkedit_filesize },
        pg,
    )?;

    if fixups_dataoff > (u32::MAX as u64)
        || fixups_datasize > (u32::MAX as u64)
        || symoff > (u32::MAX as u64)
        || nsyms > (u32::MAX as u64)
        || stroff > (u32::MAX as u64)
        || strsize > (u32::MAX as u64)
        || codesig_size > (u32::MAX as u64)
    {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Serialize `mach_header_64` + all load commands.
    let mut out: Vec<u8> = Vec::new();
    push_macho_header_64(
        &mut out,
        layout.arch,
        MH_EXECUTE,
        ncmds,
        u32::narrow(sizeofcmds),
        MH_NOUNDEFS | MH_DYLDLINK | MH_PIE,
    );

    // 1. `__PAGEZERO` (`initprot = 0`, `maxprot = 0`, `vmsize = layout.text_vmaddr`).
    push_segment_command_64(
        &mut out,
        u32::narrow(pagezero_cmd_sz),
        b"__PAGEZERO",
        0u64,
        layout.text_vmaddr,
        0u64,
        0u64,
        0u32,
        0u32,
        0u32,
        0u32,
    );

    // 2. Loadable segments (`__TEXT`, `__RODATA`/`__DATA_CONST`, `__DATA`; strictly W^X).
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        let prot = macho_perm_prot(s.perm);
        let foff = seg_file_offs[i];
        let fsz = if foff == 0u64 && s.file_size < total_hdr_bytes {
            total_hdr_bytes
        } else {
            s.file_size
        };
        push_segment_command_64(
            &mut out,
            u32::narrow(load_seg_cmd_sz),
            s.name.as_bytes(),
            s.vaddr,
            s.vm_size,
            foff,
            fsz,
            prot,
            prot,
            1u32,
            0u32,
        );
        let (sect_name, sect_flags): (&[u8], u32) = match s.perm {
            SegPerm::RX => (b"__text", 0x8000_0400u32),
            SegPerm::R => (b"__const", 0u32),
            SegPerm::RW => (b"__data", 0u32),
        };
        let (sec_addr, sec_size, sec_off): (u64, u64, u32) = if foff == 0u64 {
            let code_start = if s.file_size > total_hdr_bytes {
                total_hdr_bytes
            } else {
                0u64
            };
            (
                s.vaddr + code_start,
                if s.file_size > code_start { s.file_size - code_start } else { 0u64 },
                u32::narrow(code_start),
            )
        } else {
            if foff > (u32::MAX as u64) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            (s.vaddr, s.file_size, u32::narrow(foff))
        };
        push_section_64(
            &mut out,
            sect_name,
            s.name.as_bytes(),
            sec_addr,
            sec_size,
            sec_off,
            4u32,
            0u32,
            0u32,
            sect_flags,
        );
    }

    // 3. `__LINKEDIT` (`VM_PROT_READ`, skipped by loadable image).
    push_segment_command_64(
        &mut out,
        u32::narrow(linkedit_cmd_sz),
        b"__LINKEDIT",
        linkedit_vmaddr,
        linkedit_vmsize,
        linkedit_fileoff,
        linkedit_filesize,
        VM_PROT_READ,
        VM_PROT_READ,
        0u32,
        0u32,
    );

    // 4. `LC_DYLD_CHAINED_FIXUPS` (16 bytes).
    push_u32_le(&mut out, LC_DYLD_CHAINED_FIXUPS);
    push_u32_le(&mut out, 16u32);
    push_u32_le(&mut out, u32::narrow(fixups_dataoff));
    push_u32_le(&mut out, u32::narrow(fixups_datasize));

    // 5. `LC_SYMTAB` (24 bytes).
    push_u32_le(&mut out, LC_SYMTAB);
    push_u32_le(&mut out, 24u32);
    push_u32_le(&mut out, u32::narrow(symoff));
    push_u32_le(&mut out, u32::narrow(nsyms));
    push_u32_le(&mut out, u32::narrow(stroff));
    push_u32_le(&mut out, u32::narrow(strsize));

    // 6. `LC_DYSYMTAB` (80 bytes).
    push_u32_le(&mut out, LC_DYSYMTAB);
    push_u32_le(&mut out, 80u32);
    push_u32_le(&mut out, ilocalsym);
    push_u32_le(&mut out, nlocalsym);
    push_u32_le(&mut out, iextdefsym);
    push_u32_le(&mut out, nextdefsym);
    push_u32_le(&mut out, iundefsym);
    push_u32_le(&mut out, nundefsym);
    // Remaining 12 u32 fields (toc/modtab/extrefsym/indirectsym/extrel/locrel) are all zero.
    for _ in 0usize..12usize {
        push_u32_le(&mut out, 0u32);
    }

    // 7. `LC_LOAD_DYLINKER` ("/usr/lib/dyld\0").
    push_u32_le(&mut out, LC_LOAD_DYLINKER);
    push_u32_le(&mut out, u32::narrow(dylinker_cmd_sz));
    push_u32_le(&mut out, 12u32);
    out.extend_from_slice(MACOS_DYLD_PATH.as_bytes());
    out.push(0u8);
    let dyld_written = 12u64 + (MACOS_DYLD_PATH.len() as u64) + 1u64;
    for _ in 0usize..usize::narrow(dylinker_cmd_sz - dyld_written) {
        out.push(0u8);
    }

    // 8. `LC_MAIN` (24 bytes: `entryoff`, `stacksize`).
    push_u32_le(&mut out, LC_MAIN);
    push_u32_le(&mut out, 24u32);
    push_u64_le(&mut out, layout.entry_off);
    push_u64_le(&mut out, stack_bytes);

    // 9. `LC_LOAD_DYLIB` (sole permitted dylib: `/usr/lib/libSystem.B.dylib`).
    push_u32_le(&mut out, LC_LOAD_DYLIB);
    push_u32_le(&mut out, u32::narrow(dylib_cmd_sz));
    push_u32_le(&mut out, 24u32); // name offset
    push_u32_le(&mut out, 2u32); // timestamp
    push_u32_le(&mut out, 0x0528_0000u32); // current_version
    push_u32_le(&mut out, 0x0001_0000u32); // compatibility_version (1.0.0)
    out.extend_from_slice(MACOS_LIBSYSTEM_PATH.as_bytes());
    out.push(0u8);
    let dylib_written = 24u64 + (MACOS_LIBSYSTEM_PATH.len() as u64) + 1u64;
    for _ in 0usize..usize::narrow(dylib_cmd_sz - dylib_written) {
        out.push(0u8);
    }

    // 10. `LC_CODE_SIGNATURE` (16 bytes).
    push_u32_le(&mut out, LC_CODE_SIGNATURE);
    push_u32_le(&mut out, 16u32);
    push_u32_le(&mut out, u32::narrow(codesig_off));
    push_u32_le(&mut out, u32::narrow(codesig_size));

    // Write segment payloads at their assigned file offsets.
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        let foff = seg_file_offs[i];
        if foff == 0u64 {
            // Preserve the Mach-O header + load commands in `[0..total_hdr_bytes)` and append
            // the segment's bytes after `total_hdr_bytes`.
            let hdr_u = usize::narrow(total_hdr_bytes);
            if s.bytes.len() > hdr_u {
                out.extend_from_slice(&s.bytes[hdr_u..s.bytes.len()]);
            }
        } else {
            pad_zeros_to_len(&mut out, foff)?;
            out.extend_from_slice(s.bytes.as_slice());
        }
    }

    // Patch every encoded 64-bit chained-fixup word directly into its `RW` segment file slot,
    // verifying `seg_file_offs[s_idx] == seg.vaddr - text_vmaddr` so `tcb::spec::obj::macho::parse_chained_segs`
    // reads the exact patched file offset.
    for fi in 0usize..fixup_payload.patched_slots.len() {
        let (seg_idx, seg_off, raw_word) = fixup_payload.patched_slots[fi];
        let s_idx = seg_idx as usize;
        if s_idx >= num_segs {
            return Result::Err(ObjErr::SectionBounds);
        }
        let seg = &layout.segments[s_idx];
        if seg.vaddr < layout.text_vmaddr || seg_file_offs[s_idx] != (seg.vaddr - layout.text_vmaddr) {
            return Result::Err(ObjErr::InvalidLayout);
        }
        let abs_foff = match seg_file_offs[s_idx].checked_add(seg_off) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        let end_foff = match abs_foff.checked_add(8u64) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        if end_foff > (out.len() as u64) {
            return Result::Err(ObjErr::SectionBounds);
        }
        write_u64_le_at(&mut out, usize::narrow(abs_foff), raw_word);
    }

    // Emit `__LINKEDIT` at `linkedit_fileoff`.
    pad_zeros_to_len(&mut out, linkedit_fileoff)?;
    out.extend_from_slice(linkedit.as_slice());
    Result::Ok(out)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `macho_perm_prot` never produces a simultaneously writable and executable (`W+X`) protection.
pub law macho_perm_prot_never_wx(perm: SegPerm)
    ensures (macho_perm_prot(perm) & (VM_PROT_WRITE | VM_PROT_EXECUTE))
        != (VM_PROT_WRITE | VM_PROT_EXECUTE)
    by crush([macho_perm_prot]);

/// Every `SegPerm` encoded by `macho_perm_prot` round-trips identically through the
/// `tcb::spec::obj::macho::decode_macho_perm`.
pub law macho_perm_roundtrips_tcb(perm: SegPerm)
    ensures decode_macho_perm(macho_perm_prot(perm)) == Option::Some(perm)
    by crush([macho_perm_prot, decode_macho_perm]);

/// Any valid rebase word encoded by `encode_chained_rebase64_word` has bind bit 63 clear (`0`).
pub law chained_rebase_word_bit63_clear(target_val: u64, high8: u8, next_steps: u16, w: u64)
    requires encode_chained_rebase64_word(target_val, high8, next_steps) == Result::Ok(w)
    ensures ((w >> 63u32) & 1u64) == 0u64
    by crush([encode_chained_rebase64_word]);

/// Any valid bind word encoded by `encode_chained_bind64_word` has bind bit 63 set (`1`).
pub law chained_bind_word_bit63_set(ordinal: u32, addend: i8, next_steps: u16, w: u64)
    requires encode_chained_bind64_word(ordinal, addend, next_steps) == Result::Ok(w)
    ensures ((w >> 63u32) & 1u64) == 1u64
    by crush([encode_chained_bind64_word]);
