//! Untrusted ELF64 relocatable object (`ET_REL`) and static Linux executable (`ET_EXEC`) writer
//! (`compiler/obj/elf.tl`).:
//!
//! - Defines the shared relocatable object representation (`RelocObject`, `ObjSection`,
//!   `ObjSymbol`, `ObjRelocEntry`, presentation-only `DebugSiteSpan`, and `ObjErr`) consumed by
//!   both ELF64 and Mach-O 64 writers as well as `compiler::link::link`.
//! - Writes untrusted ELF64 little-endian relocatable objects (`ET_REL`) carrying `.text`,
//!   `.rodata`, `.data`, `.bss`, `.rela.*`, `.symtab`, `.strtab`, `.shstrtab`, and the
//!   presentation-only `.tactile.sites` `(fun, site) -> SourceSpan` debug section (outside the
//!   trusted `Image`).
//! - Writes strictly static Linux `ET_EXEC` executables mapped at `slide == 0` with page-aligned
//!   non-overlapping `PT_LOAD` segments (`W xor X`), a non-executable `PT_GNU_STACK` carrying the
//!   image's requested main stack size `S`, and ZERO `PT_INTERP`, `PT_DYNAMIC`, `.init_array`,
//!   `.fini_array`, or dynamic relocation sections so `tcb::spec::obj::elf::parse_elf64` and
//!   `tl-replay --check-exe` accept the shipped file directly.
//! - Because the writer is untrusted, every emitted byte sequence is independently re-decoded and
//!   certified by `layout_check`, `link_check`, and `data_check`.

use derive::copy::derive;
use door::types::{ObjHash, SourceSpan, SymId};
use ir::dialect::{ExternId, FunId};
use ir::fun::Callee;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use machine::a64::emit::{A64RelocKind, EmittedFun as A64EmittedFun};
use machine::x64::emit::{EmittedFun as X64EmittedFun, X64RelocKind};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::Hash;
use std::tools::blake3;
use tcb::spec::obj::elf::{
    DEFAULT_LINUX_STACK_BYTES, EM_AARCH64, EM_X86_64, ET_EXEC, PF_R, PF_W, PF_X,
    decode_elf_perm,
};
use tcb::spec::obj::image::{EXT_STUB_BASE, ObjArch, ObjOs, ranges_disjoint};
use tcb::spec::obj::reloc::{RelocKind, SegPerm};

// ---- ELF64 Format Constants (`tcb/spec/obj/elf.tl`, System V gABI / AArch64 / x86-64 psABI) ---------

/// Relocatable object file `e_type` (`ET_REL = 1`).
pub const ET_REL: u16 = 1u16;

/// Program header type `PT_LOAD` (`1`).
pub const PT_LOAD: u32 = 1u32;

/// Program header type `PT_GNU_STACK` (`0x6474_e551`, carries requested stack size `p_memsz`).
pub const PT_GNU_STACK: u32 = 0x6474_e551u32;

/// Section header type `SHT_NULL` (`0`).
pub const SHT_NULL: u32 = 0u32;

/// Section header type `SHT_PROGBITS` (`1`).
pub const SHT_PROGBITS: u32 = 1u32;

/// Section header type `SHT_SYMTAB` (`2`).
pub const SHT_SYMTAB: u32 = 2u32;

/// Section header type `SHT_STRTAB` (`3`).
pub const SHT_STRTAB: u32 = 3u32;

/// Section header type `SHT_RELA` (`4`, relocations with explicit addends; `ET_REL` only).
pub const SHT_RELA: u32 = 4u32;

/// Section header type `SHT_NOBITS` (`8`, zero-initialized `.bss`).
pub const SHT_NOBITS: u32 = 8u32;

/// Section flag `SHF_WRITE` (`0x1`).
pub const SHF_WRITE: u64 = 0x1u64;

/// Section flag `SHF_ALLOC` (`0x2`).
pub const SHF_ALLOC: u64 = 0x2u64;

/// Section flag `SHF_EXECINSTR` (`0x4`).
pub const SHF_EXECINSTR: u64 = 0x4u64;

/// ELF64 file header size in bytes (`64`).
pub const ELF64_EHDR_SIZE: u64 = 64u64;

/// ELF64 program header entry size in bytes (`56`).
pub const ELF64_PHDR_SIZE: u64 = 56u64;

/// ELF64 section header entry size in bytes (`64`).
pub const ELF64_SHDR_SIZE: u64 = 64u64;

/// ELF64 symbol table entry size in bytes (`24`).
pub const ELF64_SYM_SIZE: u64 = 24u64;

/// ELF64 `Elf64_Rela` entry size in bytes (`24`).
pub const ELF64_RELA_SIZE: u64 = 24u64;

/// Default static Linux `ET_EXEC` virtual load base (`4 MiB`, 4 KiB page-aligned).
pub const LINUX_DEFAULT_BASE_VADDR: u64 = 0x0040_0000u64;

/// Linux 4 KiB page alignment constant.
pub const LINUX_PAGE_SIZE: u64 = 4096u64;

/// AArch64 ELF relocation `R_AARCH64_ABS64` (`257`).
pub const R_AARCH64_ABS64: u32 = 257u32;

/// AArch64 ELF relocation `R_AARCH64_ADR_PREL_PG_HI21` (`275`).
pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275u32;

/// AArch64 ELF relocation `R_AARCH64_ADD_ABS_LO12_NC` (`277`).
pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277u32;

/// AArch64 ELF relocation `R_AARCH64_LDST8_ABS_LO12_NC` (`278`).
pub const R_AARCH64_LDST8_ABS_LO12_NC: u32 = 278u32;

/// AArch64 ELF relocation `R_AARCH64_CALL26` (`283`).
pub const R_AARCH64_CALL26: u32 = 283u32;

/// AArch64 ELF relocation `R_AARCH64_LDST16_ABS_LO12_NC` (`284`).
pub const R_AARCH64_LDST16_ABS_LO12_NC: u32 = 284u32;

/// AArch64 ELF relocation `R_AARCH64_LDST32_ABS_LO12_NC` (`285`).
pub const R_AARCH64_LDST32_ABS_LO12_NC: u32 = 285u32;

/// AArch64 ELF relocation `R_AARCH64_LDST64_ABS_LO12_NC` (`286`).
pub const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286u32;

/// x86-64 ELF relocation `R_X86_64_64` (`1`).
pub const R_X86_64_64: u32 = 1u32;

/// x86-64 ELF relocation `R_X86_64_PC32` (`2`).
pub const R_X86_64_PC32: u32 = 2u32;

/// x86-64 ELF relocation `R_X86_64_PLT32` (`4`).
pub const R_X86_64_PLT32: u32 = 4u32;

/// Presentation-only ELF debug section name carrying `(fun, site) -> SourceSpan` mappings.
pub const ELF_DEBUG_SITES_SECTION: &'static str = ".tactile.sites";

// ---- Shared Relocatable Object Model (`RelocObject`, `ObjErr`) --------------------------------------

/// Errors returned by the untrusted ELF64 and Mach-O 64 object writers.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ObjErr {
    /// Input object or executable layout contains zero sections or zero loadable segments.
    EmptyInput,
    /// Requested alignment is zero or not a power of two.
    InvalidAlignment(u64),
    /// Byte offset, file size, or virtual address calculation overflowed `u64::MAX`.
    SizeOverflow,
    /// Relocation kind is incompatible with the target architecture or container format.
    UnsupportedReloc,
    /// Relocation or fixup field value fell outside architectural bit-field bounds.
    RelocOutOfRange,
    /// Two symbols claimed the same symbol-table index or colliding name within one object.
    DuplicateSymbol(SymId),
    /// Referenced symbol identifier was not found in the object's symbol table.
    MissingSymbol(SymId),
    /// Section or segment offset/length exceeded backing buffer or address ceiling.
    SectionBounds,
    /// Attempted to emit a simultaneously writable and executable (`W+X`) segment.
    WxSegmentForbidden,
    /// Two functions in the same object collided on a 64-bit `FunId`.
    DuplicateFunId(FunId),
    /// Mach-O or ELF container-specific requirement (missing `__TEXT`, invalid stack size, etc.).
    InvalidLayout,
}

/// Logical section classification in a relocatable object before target container serialization.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ObjSectionKind {
    /// Executable machine code (`.text` / `__TEXT,__text`, `SegPerm::RX`).
    Text,
    /// Immutable read-only constant data (`.rodata` / `__TEXT,__const`, `SegPerm::R`).
    Rodata,
    /// Initialized read-write data (`.data` / `__DATA,__data`, `SegPerm::RW`).
    Data,
    /// Zero-initialized read-write storage (`.bss` / `__DATA,__bss`, `SegPerm::RW`).
    Bss,
    /// Presentation-only `(fun, site) -> SourceSpan` debug map (excluded from `Image`).
    DebugSiteMap,
}

impl ObjSectionKind {
    /// Returns the `SegPerm` for loadable section kinds, or `Option::None` for non-loadable
    /// presentation-only debug sections.
    pub open(pub) fn seg_perm(self) -> (perm: Option<SegPerm>)
        ensures match self {
            ObjSectionKind::Text => perm == Option::Some(SegPerm::RX),
            ObjSectionKind::Rodata => perm == Option::Some(SegPerm::R),
            ObjSectionKind::Data | ObjSectionKind::Bss => perm == Option::Some(SegPerm::RW),
            ObjSectionKind::DebugSiteMap => perm.is_none(),
        }
    {
        match self {
            ObjSectionKind::Text => Option::Some(SegPerm::RX),
            ObjSectionKind::Rodata => Option::Some(SegPerm::R),
            ObjSectionKind::Data | ObjSectionKind::Bss => Option::Some(SegPerm::RW),
            ObjSectionKind::DebugSiteMap => Option::None,
        }
    }
}

/// Linkage binding of one symbol in a relocatable object.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ObjSymBind {
    /// File-local symbol (`STB_LOCAL`).
    Local,
    /// Globally visible symbol (`STB_GLOBAL`).
    Global,
}

/// Semantic kind of one symbol in a relocatable object.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ObjSymKind {
    /// Executable function symbol (`STT_FUNC`).
    Func,
    /// Constant or static data object (`STT_OBJECT`).
    Object,
    /// Section anchor symbol (`STT_SECTION`).
    Section,
    /// Undefined foreign import symbol (`SHN_UNDEF` / `N_UNDF`).
    Extern,
}

/// One symbol-table record in a relocatable object (`RelocObject`).
#[derive(Clone, Eq)]
pub struct ObjSymbol {
    /// Dense symbol-table index (`tcb::spec::obj::reloc::SymId`).
    pub id: SymId,
    /// Linker symbol name (UTF-8 / ASCII without embedded NUL bytes).
    pub name: String,
    /// Defining section index in `RelocObject.sections`, or `Option::None` if undefined extern.
    pub section: Option<u32>,
    /// Byte offset inside `section` (0 if undefined).
    pub offset: u64,
    /// Byte size of the defined function or constant object.
    pub size: u64,
    /// Local vs global linkage binding.
    pub bind: ObjSymBind,
    /// Symbol classification.
    pub kind: ObjSymKind,
    /// Whether this symbol is defined inside the object (`section.is_some()`).
    pub defined: bool,
    /// Internal `FunId` when this symbol defines a Tactile function.
    pub fun_id: Option<FunId>,
    /// Imported `ExternId` when this symbol names a foreign/syscall extern.
    pub ext_id: Option<ExternId>,
}

impl Drop for ObjSymbol {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjSymbol {
            id: _,
            name,
            section: _,
            offset: _,
            size: _,
            bind: _,
            kind: _,
            defined: _,
            fun_id: _,
            ext_id: _,
        } = self;
        let _ = name;
    }
}

/// One static relocation entry inside a relocatable object section.
#[derive(Copy, Clone, Eq, Hash)]
pub struct ObjRelocEntry {
    /// Index of the section in `RelocObject.sections` containing the patch site.
    pub section: u32,
    /// Byte offset inside `section` where the relocation applies.
    pub offset: u64,
    /// Referenced symbol identifier in `RelocObject.symbols`.
    pub sym: SymId,
    /// Target relocation encoding kind (`tcb::spec::obj::reloc::RelocKind`).
    pub kind: RelocKind,
    /// Signed byte addend applied to the resolved symbol address.
    pub addend: i64,
}

/// Presentation-only `(fun, site) -> SourceSpan` debug record.
///
/// Stored outside the trusted `Image` segments so trap diagnostics report source locations without
/// widening the trusted loader model.
#[derive(Copy, Clone, Eq)]
pub struct DebugSiteSpan {
    /// Owning function identifier.
    pub fun: FunId,
    /// Function-local numbered trap site index.
    pub site: u32,
    /// Relative byte offset of the trap instruction inside `fun`'s code slice.
    pub pc_off: u32,
    /// Source span associated with `(fun, site)`.
    pub span: SourceSpan,
}

/// One section inside a relocatable object (`RelocObject`).
#[derive(Clone, Eq)]
pub struct ObjSection {
    /// Container section name (for example `".text"`, `".rodata"`, `"__text"`).
    pub name: String,
    /// Logical section kind governing permissions and loadability.
    pub kind: ObjSectionKind,
    /// Required power-of-two byte alignment (`>= 1`).
    pub align: u64,
    /// Initialized section bytes (empty for `ObjSectionKind::Bss`).
    pub bytes: Vec<u8>,
    /// Total in-memory byte size (`bytes.len() <= mem_size`).
    pub mem_size: u64,
}

impl Drop for ObjSection {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObjSection {
            name,
            kind: _,
            align: _,
            bytes,
            mem_size: _,
        } = self;
        let _ = (name, bytes);
    }
}

/// Target-neutral relocatable object produced from emitted machine functions before linking.
#[derive(Clone, Eq)]
pub struct RelocObject {
    /// Target CPU architecture (`A64` or `X64`).
    pub arch: ObjArch,
    /// Target operating system (`Linux` or `MacOs`).
    pub os: ObjOs,
    /// Ordered sections (`.text`, `.rodata`, `.data`, `.bss`, optional `.tactile.sites`).
    pub sections: Vec<ObjSection>,
    /// Object symbol table keyed by dense `SymId`.
    pub symbols: Vec<ObjSymbol>,
    /// Static relocations referencing `sections` and `symbols`.
    pub relocs: Vec<ObjRelocEntry>,
    /// Presentation-only `(fun, site) -> SourceSpan` debug table (excluded from `Image`).
    pub debug_sites: Vec<DebugSiteSpan>,
    /// Content-addressed BLAKE3 hash of the serialized object bytes (`store` `ObjectKind::Object`).
    pub content_hash: ObjHash,
}

impl Drop for RelocObject {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RelocObject {
            arch: _,
            os: _,
            sections,
            symbols,
            relocs,
            debug_sites,
            content_hash: _,
        } = self;
        let _ = (sections, symbols, relocs, debug_sites);
    }
}

// ---- ELF64 Static Executable Layout (`ET_EXEC`) -----------------------------------------------------

/// One `PT_LOAD` segment prepared for static Linux `ET_EXEC` serialization.
#[derive(Clone, Eq)]
pub struct ElfExecSegment {
    /// Static virtual base address (`slide == 0`, 4 KiB page-aligned).
    pub vaddr: u64,
    /// File byte offset (`(vaddr & 0xfff) == (file_off & 0xfff)`).
    pub file_off: u64,
    /// Number of initialized bytes stored in the ELF file (`file_size == bytes.len()`).
    pub file_size: u64,
    /// Total virtual memory size (`file_size <= mem_size`, tail zero-filled).
    pub mem_size: u64,
    /// Segment page alignment (`>= 4096`, power of two).
    pub align: u64,
    /// Non-WX segment permissions (`RX`, `R`, or `RW`).
    pub perm: SegPerm,
    /// Initialized segment bytes.
    pub bytes: Vec<u8>,
}

impl Drop for ElfExecSegment {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ElfExecSegment {
            vaddr: _,
            file_off: _,
            file_size: _,
            mem_size: _,
            align: _,
            perm: _,
            bytes,
        } = self;
        let _ = bytes;
    }
}

/// Complete layout for a static Linux `ET_EXEC` executable emitted by `write_elf64_exec`.
#[derive(Clone, Eq)]
pub struct ElfExecLayout {
    /// Target CPU architecture (`EM_AARCH64` or `EM_X86_64`).
    pub arch: ObjArch,
    /// Static virtual address of `_start` inside an `RX` segment.
    pub entry_vaddr: u64,
    /// Requested main-thread stack size written to `PT_GNU_STACK.p_memsz` (`> 0`, default `8 MiB`).
    pub stack_bytes: u64,
    /// Strictly increasing, disjoint, 4 KiB page-aligned `PT_LOAD` segments.
    pub segments: Vec<ElfExecSegment>,
    /// Static `.symtab` symbols (every non-local symbol must be defined).
    pub symbols: Vec<ObjSymbol>,
    /// Presentation-only `(fun, site) -> SourceSpan` debug records written to `.tactile.sites`.
    pub debug_sites: Vec<DebugSiteSpan>,
}

impl Drop for ElfExecLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ElfExecLayout {
            arch: _,
            entry_vaddr: _,
            stack_bytes: _,
            segments,
            symbols,
            debug_sites,
        } = self;
        let _ = (segments, symbols, debug_sites);
    }
}

// ---- Ghost Validity Specification (`tcb/spec/obj/elf.tl` Alignment) ---------------------------------

/// Ghost validity predicate for `ElfExecLayout`: non-empty, 4 KiB page-aligned, pairwise disjoint
/// segments below `EXT_STUB_BASE`, `entry_vaddr` inside an `RX` segment, positive `stack_bytes`,
/// and every symbol defined (strictly static Linux `ET_EXEC`).
pub open(pub) ghost fn elf_exec_layout_valid(layout: &ElfExecLayout) -> Prop {
    let segs = layout.segments.view();
    let syms = layout.symbols.view();
    segs.len() > 0
        && layout.stack_bytes > 0u64
        && (layout.arch != ObjArch::A64 || (layout.entry_vaddr & 3u64) == 0u64)
        && forall i in 0..segs.len() {
            let s = segs.index_at(i);
            s.mem_size > 0u64
                && s.file_size <= s.mem_size
                && (s.file_size as Nat) == s.bytes.view().len()
                && ((s.vaddr as Nat) % 4096) == 0
                && (s.vaddr & 0xfffu64) == (s.file_off & 0xfffu64)
                && (s.vaddr as Nat) + (s.mem_size as Nat) <= (EXT_STUB_BASE as Nat)
        }
        && forall i in 0..segs.len(), j in 0..segs.len() {
            i == j
                || ranges_disjoint(
                    segs.index_at(i).vaddr as Nat,
                    segs.index_at(i).mem_size as Nat,
                    segs.index_at(j).vaddr as Nat,
                    segs.index_at(j).mem_size as Nat,
                )
        }
        && exists i in 0..segs.len() {
            let s = segs.index_at(i);
            s.perm == SegPerm::RX
                && (s.vaddr as Nat) <= (layout.entry_vaddr as Nat)
                && (layout.entry_vaddr as Nat) + 4 <= (s.vaddr as Nat) + (s.mem_size as Nat)
        }
        && forall k in 0..syms.len() {
            syms.index_at(k).defined
        }
}

// ---- Normative Encoding Helpers (`SegPerm`, `ObjArch`, Relocations) ---------------------------------

/// Maps target `ObjArch` to its ELF64 `e_machine` constant (`EM_AARCH64` or `EM_X86_64`).
pub open(pub) fn elf_machine_for_arch(arch: ObjArch) -> (mach: u16)
    ensures mach == EM_AARCH64 || mach == EM_X86_64
{
    match arch {
        ObjArch::A64 => EM_AARCH64,
        ObjArch::X64 => EM_X86_64,
    }
}

/// Converts `SegPerm` into ELF64 `p_flags`, guaranteeing `PF_W | PF_X` is never emitted.
pub open(pub) fn elf_perm_flags(perm: SegPerm) -> (flags: u32)
    ensures (flags & PF_R) != 0u32 && (flags & (PF_W | PF_X)) != (PF_W | PF_X)
{
    match perm {
        SegPerm::RX => PF_R | PF_X,
        SegPerm::R => PF_R,
        SegPerm::RW => PF_R | PF_W,
    }
}

/// Maps `(arch, RelocKind)` to the exact ELF64 `Elf64_Rela` relocation type code.
pub open(pub) fn elf_reloc_type(arch: ObjArch, kind: RelocKind) -> (r: Result<u32, ObjErr>)
    ensures match r {
        Result::Ok(code) => code > 0u32,
        Result::Err(e) => e == ObjErr::UnsupportedReloc,
    }
{
    match (arch, kind) {
        (ObjArch::A64, RelocKind::Abs64) => Result::Ok(R_AARCH64_ABS64),
        (ObjArch::A64, RelocKind::A64Call26) => Result::Ok(R_AARCH64_CALL26),
        (ObjArch::A64, RelocKind::A64AdrpHi21) => Result::Ok(R_AARCH64_ADR_PREL_PG_HI21),
        (ObjArch::A64, RelocKind::A64AddLo12) => Result::Ok(R_AARCH64_ADD_ABS_LO12_NC),
        (ObjArch::A64, RelocKind::A64LdrLo12(0u8)) => Result::Ok(R_AARCH64_LDST8_ABS_LO12_NC),
        (ObjArch::A64, RelocKind::A64LdrLo12(1u8)) => Result::Ok(R_AARCH64_LDST16_ABS_LO12_NC),
        (ObjArch::A64, RelocKind::A64LdrLo12(2u8)) => Result::Ok(R_AARCH64_LDST32_ABS_LO12_NC),
        (ObjArch::A64, RelocKind::A64LdrLo12(3u8)) => Result::Ok(R_AARCH64_LDST64_ABS_LO12_NC),
        (ObjArch::X64, RelocKind::Abs64) => Result::Ok(R_X86_64_64),
        (ObjArch::X64, RelocKind::X64Pc32) => Result::Ok(R_X86_64_PC32),
        (ObjArch::X64, RelocKind::X64Plt32) => Result::Ok(R_X86_64_PLT32),
        _ => Result::Err(ObjErr::UnsupportedReloc),
    }
}

/// Converts a machine-layer A64 encoder `A64RelocKind` into `RelocKind` (`ldr_scale <= 3`).
pub open(pub) fn a64_reloc_to_tcb(kind: A64RelocKind, ldr_scale: u8) -> (r: Result<RelocKind, ObjErr>)
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e == ObjErr::UnsupportedReloc,
    }
{
    match kind {
        A64RelocKind::Bl26 | A64RelocKind::B26 => Result::Ok(RelocKind::A64Call26),
        A64RelocKind::AdrpPage21 => Result::Ok(RelocKind::A64AdrpHi21),
        A64RelocKind::AddLo12 => Result::Ok(RelocKind::A64AddLo12),
        A64RelocKind::LdrLo12 => {
            if ldr_scale <= 3u8 {
                Result::Ok(RelocKind::A64LdrLo12(ldr_scale))
            } else {
                Result::Err(ObjErr::UnsupportedReloc)
            }
        }
        A64RelocKind::Abs64 => Result::Ok(RelocKind::Abs64),
    }
}

/// Converts a machine-layer x86-64 encoder `X64RelocKind` into `RelocKind`.
pub open(pub) fn x64_reloc_to_tcb(kind: X64RelocKind) -> (r: Result<RelocKind, ObjErr>)
    ensures match r {
        Result::Ok(_) => true,
        Result::Err(e) => e == ObjErr::UnsupportedReloc,
    }
{
    match kind {
        X64RelocKind::CallRel32 | X64RelocKind::JmpRel32 => Result::Ok(RelocKind::X64Plt32),
        X64RelocKind::RipRel32 => Result::Ok(RelocKind::X64Pc32),
        X64RelocKind::Abs64 => Result::Ok(RelocKind::Abs64),
        X64RelocKind::GotPcRel32 => Result::Err(ObjErr::UnsupportedReloc),
    }
}

/// Computes the canonical `ObjHash` (BLAKE3 digest) of serialized object bytes.
pub fn elf_obj_hash(bytes: &[u8]) -> (h: ObjHash)
    ensures h == ObjHash::from_digest(blake3::hash(bytes))
{
    ObjHash::from_digest(blake3::hash(bytes))
}

// ---- Shared Little-Endian & Binary Serialization Helpers (`pub(crate)` for `macho.tl`) --------------

/// Returns `true` iff `n` is a non-zero power of two.
pub(crate) open(crate) fn is_pow2_u64(n: u64) -> (ok: bool)
    ensures ok <==> (n > 0u64 && (n & (n - 1u64)) == 0u64)
{
    n > 0u64 && (n & (n - 1u64)) == 0u64
}

/// Checked alignment rounding `align_up(val, align)` in `u64`.
pub(crate) fn align_up_u64_checked(val: u64, align: u64) -> (r: Result<u64, ObjErr>)
    ensures match r {
        Result::Ok(a) => is_pow2_u64(align) && a >= val && (a % align) == 0u64,
        Result::Err(_) => true,
    }
{
    if !is_pow2_u64(align) {
        return Result::Err(ObjErr::InvalidAlignment(align));
    }
    let mask = align - 1u64;
    match val.checked_add(mask) {
        Option::Some(sum) => Result::Ok(sum & !mask),
        Option::None => Result::Err(ObjErr::SizeOverflow),
    }
}

/// Appends a little-endian `u16` to `buf`.
pub(crate) fn push_u16_le(buf: &mut Vec<u8>, v: u16) with Alloc
    ensures buf.len() == old(buf).len() + 2usize
{
    buf.push(u8::truncate(v));
    buf.push(u8::truncate(v >> 8u32));
}

/// Appends a little-endian `u32` to `buf`.
pub(crate) fn push_u32_le(buf: &mut Vec<u8>, v: u32) with Alloc
    ensures buf.len() == old(buf).len() + 4usize
{
    buf.push(u8::truncate(v));
    buf.push(u8::truncate(v >> 8u32));
    buf.push(u8::truncate(v >> 16u32));
    buf.push(u8::truncate(v >> 24u32));
}

/// Appends a little-endian `u64` to `buf`.
pub(crate) fn push_u64_le(buf: &mut Vec<u8>, v: u64) with Alloc
    ensures buf.len() == old(buf).len() + 8usize
{
    push_u32_le(buf, u32::truncate(v));
    push_u32_le(buf, u32::truncate(v >> 32u32));
}

/// Overwrites a little-endian `u16` at byte offset `at` in `buf`.
pub(crate) fn write_u16_le_at(buf: &mut Vec<u8>, at: usize, v: u16)
    requires at + 2usize <= buf.len()
    ensures buf.len() == old(buf).len()
{
    buf.update(at, |b| *b = u8::truncate(v));
    buf.update(at + 1usize, |b| *b = u8::truncate(v >> 8u32));
}

/// Overwrites a little-endian `u32` at byte offset `at` in `buf`.
pub(crate) fn write_u32_le_at(buf: &mut Vec<u8>, at: usize, v: u32)
    requires at + 4usize <= buf.len()
    ensures buf.len() == old(buf).len()
{
    buf.update(at, |b| *b = u8::truncate(v));
    buf.update(at + 1usize, |b| *b = u8::truncate(v >> 8u32));
    buf.update(at + 2usize, |b| *b = u8::truncate(v >> 16u32));
    buf.update(at + 3usize, |b| *b = u8::truncate(v >> 24u32));
}

/// Overwrites a little-endian `u64` at byte offset `at` in `buf`.
pub(crate) fn write_u64_le_at(buf: &mut Vec<u8>, at: usize, v: u64)
    requires at + 8usize <= buf.len()
    ensures buf.len() == old(buf).len()
{
    write_u32_le_at(buf, at, u32::truncate(v));
    write_u32_le_at(buf, at + 4usize, u32::truncate(v >> 32u32));
}

/// Zero-pads `buf` up to a multiple of power-of-two `align`.
pub(crate) fn pad_zeros_to_align(buf: &mut Vec<u8>, align: u64) -> (r: Result<u64, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(new_len) => (new_len as usize) == buf.len() && buf.len() >= old(buf).len(),
        Result::Err(_) => true,
    }
{
    let cur = buf.len() as u64;
    let target = align_up_u64_checked(cur, align)?;
    let pad = target - cur;
    if pad > (usize::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let pad_u = usize::narrow(pad);
    for _ in 0usize..pad_u {
        buf.push(0u8);
    }
    Result::Ok(target)
}

/// Zero-pads `buf` up to exact target byte length `target_len`.
pub(crate) fn pad_zeros_to_len(buf: &mut Vec<u8>, target_len: u64) -> (r: Result<(), ObjErr>) with Alloc
    ensures match r {
        Result::Ok(()) => (buf.len() as u64) == target_len,
        Result::Err(_) => true,
    }
{
    let cur = buf.len() as u64;
    if target_len < cur {
        return Result::Err(ObjErr::SectionBounds);
    }
    let pad = target_len - cur;
    if pad > (usize::MAX as u64) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let pad_u = usize::narrow(pad);
    for _ in 0usize..pad_u {
        buf.push(0u8);
    }
    Result::Ok(())
}

/// Appends 16 lowercase hexadecimal digits of `v` onto `out`.
fn push_hex_u64(out: &mut String, v: u64) with Alloc {
    let digits = b"0123456789abcdef";
    let mut bytes: Vec<u8> = Vec::with_capacity(16usize);
    for i in 0usize..16usize {
        let shift: u32 = (15u32 - u32::narrow(i)) * 4u32;
        let nib = usize::narrow((v >> shift) & 0xfu64);
        bytes.push(digits[nib]);
    }
    match String::from_utf8(bytes) {
        Result::Ok(s) => out.push_str(s.as_str()),
        Result::Err(_) => {}
    }
}

/// Deterministic symbol name `"fn_<16hex>"` for an internal `FunId`.
pub(crate) fn fun_sym_name(fid: FunId) -> (name: String) with Alloc
    ensures name.len() == 19usize
{
    let mut s = String::from_str("fn_");
    push_hex_u64(&mut s, fid.raw());
    s
}

/// Deterministic symbol name `"ext_<16hex>"` for an imported `ExternId`.
pub(crate) fn ext_sym_name(eid: ExternId) -> (name: String) with Alloc
    ensures name.len() == 20usize
{
    let mut s = String::from_str("ext_");
    push_hex_u64(&mut s, eid.raw());
    s
}

/// Serializes presentation-only `(fun, site) -> SourceSpan` debug records into binary `.tactile.sites`
/// bytes (strictly non-loadable, outside the trusted `Image`).
pub(crate) fn encode_debug_sites(sites: &[DebugSiteSpan]) -> (out: Vec<u8>) with Alloc
    ensures out.len() >= 12usize
{
    let mut out: Vec<u8> = Vec::new();
    // Magic "TLST" + format version 1 + record count.
    out.push(b'T');
    out.push(b'L');
    out.push(b'S');
    out.push(b'T');
    push_u32_le(&mut out, 1u32);
    push_u32_le(&mut out, u32::truncate(sites.len()));
    for i in 0usize..sites.len() {
        let s = sites[i];
        push_u64_le(&mut out, s.fun.raw());
        push_u32_le(&mut out, s.site);
        push_u32_le(&mut out, s.pc_off);
        out.extend_from_slice(s.span.file.as_bytes().as_slice());
        push_u32_le(&mut out, s.span.line);
        push_u32_le(&mut out, s.span.col);
        push_u32_le(&mut out, s.span.len);
    }
    out
}

/// Appends NUL-terminated `s` into ELF string table `tab`, returning its starting byte offset.
fn strtab_add(tab: &mut Vec<u8>, s: &[u8]) -> (r: Result<u32, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(_) => tab.len() >= old(tab).len() + 1usize,
        Result::Err(_) => true,
    }
{
    if tab.len() > (u32::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let off = u32::narrow(tab.len());
    for i in 0usize..s.len() {
        if s[i] == 0u8 {
            return Result::Err(ObjErr::InvalidLayout);
        }
        tab.push(s[i]);
    }
    tab.push(0u8);
    Result::Ok(off)
}

/// Extracts the 2-bit A64 unsigned-offset `ldr` access-width scale (`0..=3`) from instruction word
/// bits `31..30` at `pc_off`.
pub(crate) fn a64_ldr_scale_at(code: &[u8], pc_off: usize) -> (scale: u8)
    requires pc_off + 4usize <= code.len()
    ensures scale <= 3u8
{
    (code[pc_off + 3usize] >> 6u32) & 3u8
}

/// Looks up or appends an undefined symbol for `target` in `symbols`, returning its `SymId`.
pub(crate) fn resolve_or_add_callee_sym(
    symbols: &mut Vec<ObjSymbol>,
    target: Callee,
    prefix_underscore: bool,
) -> (r: Result<SymId, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(_) => symbols.len() >= old(symbols).len(),
        Result::Err(_) => true,
    }
{
    match target {
        Callee::Direct(fid) => {
            for i in 0usize..symbols.len() {
                if symbols[i].fun_id == Option::Some(fid) {
                    return Result::Ok(symbols[i].id);
                }
            }
            if symbols.len() > (u32::MAX as usize) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let sid = SymId(u32::narrow(symbols.len()));
            let mut name = if prefix_underscore {
                String::from_str("_")
            } else {
                String::new()
            };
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
            Result::Ok(sid)
        }
        Callee::Extern(eid) => {
            for i in 0usize..symbols.len() {
                if symbols[i].ext_id == Option::Some(eid) {
                    return Result::Ok(symbols[i].id);
                }
            }
            if symbols.len() > (u32::MAX as usize) {
                return Result::Err(ObjErr::SizeOverflow);
            }
            let sid = SymId(u32::narrow(symbols.len()));
            let mut name = if prefix_underscore {
                String::from_str("_")
            } else {
                String::new()
            };
            let base = ext_sym_name(eid);
            name.push_str(base.as_str());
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
            Result::Ok(sid)
        }
    }
}

/// Appends A64 `nop` (`0xd503_201f`) instructions to align `text_bytes` to 16 bytes.
pub(crate) fn pad_a64_nops_16(text_bytes: &mut Vec<u8>) with Alloc {
    let rem = text_bytes.len() % 16usize;
    if rem != 0usize {
        let pad = 16usize - rem;
        let nops = pad / 4usize;
        for _ in 0usize..nops {
            push_u32_le(text_bytes, 0xd503_201fu32);
        }
        let tail = pad % 4usize;
        for _ in 0usize..tail {
            text_bytes.push(0u8);
        }
    }
}

/// Appends x86-64 `nop` (`0x90`) bytes to align `text_bytes` to 16 bytes.
pub(crate) fn pad_x64_nops_16(text_bytes: &mut Vec<u8>) with Alloc {
    let rem = text_bytes.len() % 16usize;
    if rem != 0usize {
        let pad = 16usize - rem;
        for _ in 0usize..pad {
            text_bytes.push(0x90u8);
        }
    }
}

/// Writes one 64-byte `Elf64_Shdr` entry into `out`.
fn push_elf64_shdr(
    out: &mut Vec<u8>,
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
) with Alloc
    ensures out.len() == old(out).len() + 64usize
{
    push_u32_le(out, sh_name);
    push_u32_le(out, sh_type);
    push_u64_le(out, sh_flags);
    push_u64_le(out, sh_addr);
    push_u64_le(out, sh_offset);
    push_u64_le(out, sh_size);
    push_u32_le(out, sh_link);
    push_u32_le(out, sh_info);
    push_u64_le(out, sh_addralign);
    push_u64_le(out, sh_entsize);
}

/// Writes one 56-byte `Elf64_Phdr` entry into `out`.
fn push_elf64_phdr(
    out: &mut Vec<u8>,
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_paddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) with Alloc
    ensures out.len() == old(out).len() + 56usize
{
    push_u32_le(out, p_type);
    push_u32_le(out, p_flags);
    push_u64_le(out, p_offset);
    push_u64_le(out, p_vaddr);
    push_u64_le(out, p_paddr);
    push_u64_le(out, p_filesz);
    push_u64_le(out, p_memsz);
    push_u64_le(out, p_align);
}

/// Writes one 24-byte `Elf64_Sym` entry into `out`.
fn push_elf64_sym(
    out: &mut Vec<u8>,
    st_name: u32,
    bind: ObjSymBind,
    kind: ObjSymKind,
    st_shndx: u16,
    st_value: u64,
    st_size: u64,
) with Alloc
    ensures out.len() == old(out).len() + 24usize
{
    let bind_bits: u8 = match bind {
        ObjSymBind::Local => 0u8,
        ObjSymBind::Global => 1u8,
    };
    let type_bits: u8 = match kind {
        ObjSymKind::Extern => 0u8,
        ObjSymKind::Object => 1u8,
        ObjSymKind::Func => 2u8,
        ObjSymKind::Section => 3u8,
    };
    let st_info: u8 = (bind_bits << 4u32) | type_bits;
    push_u32_le(out, st_name);
    out.push(st_info);
    out.push(0u8);
    push_u16_le(out, st_shndx);
    push_u64_le(out, st_value);
    push_u64_le(out, st_size);
}

/// Writes the 64-byte `Elf64_Ehdr` header at the start of `out`.
fn push_elf64_ehdr(
    out: &mut Vec<u8>,
    e_type: u16,
    e_machine: u16,
    e_entry: u64,
    e_phoff: u64,
    e_shoff: u64,
    e_phentsize: u16,
    e_phnum: u16,
    e_shentsize: u16,
    e_shnum: u16,
    e_shstrndx: u16,
) with Alloc
    ensures out.len() == old(out).len() + 64usize
{
    // e_ident[0..16]: "\x7fELF", ELFCLASS64 (2), ELFDATA2LSB (1), EV_CURRENT (1), ELFOSABI_NONE (0)
    out.push(0x7fu8);
    out.push(b'E');
    out.push(b'L');
    out.push(b'F');
    out.push(2u8);
    out.push(1u8);
    out.push(1u8);
    out.push(0u8);
    for _ in 0usize..8usize {
        out.push(0u8);
    }
    push_u16_le(out, e_type);
    push_u16_le(out, e_machine);
    push_u32_le(out, 1u32);
    push_u64_le(out, e_entry);
    push_u64_le(out, e_phoff);
    push_u64_le(out, e_shoff);
    push_u32_le(out, 0u32);
    push_u16_le(out, 64u16);
    push_u16_le(out, e_phentsize);
    push_u16_le(out, e_phnum);
    push_u16_le(out, e_shentsize);
    push_u16_le(out, e_shnum);
    push_u16_le(out, e_shstrndx);
}

/// Internal section header descriptor collected before emitting the `Elf64_Shdr` table.
struct ElfShdrDesc {
    name_off: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
}

// ---- Untrusted ELF64 Object & Static `ET_EXEC` Writers ----------------------------------------------

/// Assembles an untrusted Linux AArch64 `RelocObject` from emitted A64 functions, `.rodata` bytes,
/// and presentation-only `(fun, site) -> SourceSpan` debug mappings.
pub fn build_a64_elf_object(
    funs: &[A64EmittedFun],
    rodata: &[u8],
    debug_sites: Vec<DebugSiteSpan>,
) -> (r: Result<RelocObject, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(obj) => obj.arch == ObjArch::A64 && obj.os == ObjOs::Linux,
        Result::Err(_) => true,
    }
{
    if funs.len() == 0usize && rodata.len() == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }

    // Check pairwise FunId uniqueness inside this object.
    for i in 0usize..funs.len() {
        if (funs[i].code.len() % 4usize) != 0usize {
            return Result::Err(ObjErr::InvalidLayout);
        }
        for j in 0usize..i {
            if funs[j].fid == funs[i].fid {
                return Result::Err(ObjErr::DuplicateFunId(funs[i].fid));
            }
        }
    }

    let mut text_bytes: Vec<u8> = Vec::new();
    let mut symbols: Vec<ObjSymbol> = Vec::new();
    let mut fun_offsets: Vec<u64> = Vec::with_capacity(funs.len());

    // Emit all defined functions into `.text` (16-byte aligned with A64 `nop` padding).
    for i in 0usize..funs.len() {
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
        let sid = SymId(u32::narrow(symbols.len()));
        symbols.push(ObjSymbol {
            id: sid,
            name: fun_sym_name(funs[i].fid),
            section: Option::Some(0u32),
            offset: fun_off,
            size: code_len,
            bind: ObjSymBind::Global,
            kind: ObjSymKind::Func,
            defined: true,
            fun_id: Option::Some(funs[i].fid),
            ext_id: Option::None,
        });
    }

    // Translate every function's relocation requests into section-0 `ObjRelocEntry` records.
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
            let tgt_sym = resolve_or_add_callee_sym(&mut symbols, req.target, false)?;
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

    // Assemble sections: `.text`, optional `.rodata`, optional `.tactile.sites`.
    let mut sections: Vec<ObjSection> = Vec::new();
    let text_len = text_bytes.len() as u64;
    sections.push(ObjSection {
        name: String::from_str(".text"),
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
            name: String::from_str(".rodata"),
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
            name: String::from_str(ELF_DEBUG_SITES_SECTION),
            kind: ObjSectionKind::DebugSiteMap,
            align: 8u64,
            bytes: dbg_bytes,
            mem_size: dbg_len,
        });
    }

    let mut obj = RelocObject {
        arch: ObjArch::A64,
        os: ObjOs::Linux,
        sections,
        symbols,
        relocs,
        debug_sites,
        content_hash: ObjHash::ZERO,
    };
    let serialized = write_elf64_reloc(&obj)?;
    obj.content_hash = elf_obj_hash(serialized.as_slice());
    Result::Ok(obj)
}

/// Assembles an untrusted Linux x86-64 `RelocObject` from emitted x86-64 functions, `.rodata`
/// bytes, and presentation-only `(fun, site) -> SourceSpan` debug mappings.
pub fn build_x64_elf_object(
    funs: &[X64EmittedFun],
    rodata: &[u8],
    debug_sites: Vec<DebugSiteSpan>,
) -> (r: Result<RelocObject, ObjErr>) with Alloc
    ensures match r {
        Result::Ok(obj) => obj.arch == ObjArch::X64 && obj.os == ObjOs::Linux,
        Result::Err(_) => true,
    }
{
    if funs.len() == 0usize && rodata.len() == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }

    // Check pairwise FunId uniqueness inside this object.
    for i in 0usize..funs.len() {
        for j in 0usize..i {
            if funs[j].fid == funs[i].fid {
                return Result::Err(ObjErr::DuplicateFunId(funs[i].fid));
            }
        }
    }

    let mut text_bytes: Vec<u8> = Vec::new();
    let mut symbols: Vec<ObjSymbol> = Vec::new();
    let mut fun_offsets: Vec<u64> = Vec::with_capacity(funs.len());

    // Emit all defined functions into `.text` (16-byte aligned with x86-64 `nop` padding).
    for i in 0usize..funs.len() {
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
        let sid = SymId(u32::narrow(symbols.len()));
        symbols.push(ObjSymbol {
            id: sid,
            name: fun_sym_name(funs[i].fid),
            section: Option::Some(0u32),
            offset: fun_off,
            size: code_len,
            bind: ObjSymBind::Global,
            kind: ObjSymKind::Func,
            defined: true,
            fun_id: Option::Some(funs[i].fid),
            ext_id: Option::None,
        });
    }

    // Translate every function's relocation requests into section-0 `ObjRelocEntry` records.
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
            let tgt_sym = resolve_or_add_callee_sym(&mut symbols, req.target, false)?;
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
        name: String::from_str(".text"),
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
            name: String::from_str(".rodata"),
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
            name: String::from_str(ELF_DEBUG_SITES_SECTION),
            kind: ObjSectionKind::DebugSiteMap,
            align: 8u64,
            bytes: dbg_bytes,
            mem_size: dbg_len,
        });
    }

    let mut obj = RelocObject {
        arch: ObjArch::X64,
        os: ObjOs::Linux,
        sections,
        symbols,
        relocs,
        debug_sites,
        content_hash: ObjHash::ZERO,
    };
    let serialized = write_elf64_reloc(&obj)?;
    obj.content_hash = elf_obj_hash(serialized.as_slice());
    Result::Ok(obj)
}

/// Serializes a relocatable `RelocObject` into little-endian ELF64 `ET_REL` (`.o`) bytes containing
/// `.text`, `.rodata`, `.data`, `.bss`, `.rela.*`, `.symtab`, `.strtab`, `.shstrtab`, and optional
/// presentation-only `.tactile.sites`.
pub fn write_elf64_reloc(obj: &RelocObject) -> (r: Result<Vec<u8>, ObjErr>) with Alloc
    requires obj.os == ObjOs::Linux
    ensures match r {
        Result::Ok(bytes) => bytes.len() >= (ELF64_EHDR_SIZE as usize),
        Result::Err(_) => true,
    }
{
    if obj.sections.len() == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }

    // Validate all input sections.
    for i in 0usize..obj.sections.len() {
        let s = &obj.sections[i];
        if !is_pow2_u64(s.align) {
            return Result::Err(ObjErr::InvalidAlignment(s.align));
        }
        if (s.bytes.len() as u64) > s.mem_size {
            return Result::Err(ObjErr::SectionBounds);
        }
    }

    // Validate symbols (no duplicate SymId, valid section index if defined).
    for i in 0usize..obj.symbols.len() {
        let sym = &obj.symbols[i];
        for j in 0usize..i {
            if obj.symbols[j].id == sym.id {
                return Result::Err(ObjErr::DuplicateSymbol(sym.id));
            }
        }
        match sym.section {
            Option::Some(sec_idx) => {
                if (sec_idx as usize) >= obj.sections.len() {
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

    // Partition symbols: ELF requires all STB_LOCAL symbols before STB_GLOBAL symbols.
    // Record mapping `(SymId, elf_sym_index)` so `.rela.*` entries point to the exact ELF index.
    let mut ordered_sym_indices: Vec<usize> = Vec::with_capacity(obj.symbols.len());
    for i in 0usize..obj.symbols.len() {
        if obj.symbols[i].bind == ObjSymBind::Local {
            ordered_sym_indices.push(i);
        }
    }
    let first_nonlocal_elf_idx = ordered_sym_indices.len() + 1usize;
    for i in 0usize..obj.symbols.len() {
        if obj.symbols[i].bind == ObjSymBind::Global {
            ordered_sym_indices.push(i);
        }
    }
    if first_nonlocal_elf_idx > (u32::MAX as usize) || ordered_sym_indices.len() >= (u32::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Validate every relocation against sections, symbols, and arch-specific ELF relocation types.
    let mut reloc_elf_types: Vec<u32> = Vec::with_capacity(obj.relocs.len());
    let mut reloc_elf_syms: Vec<u32> = Vec::with_capacity(obj.relocs.len());
    let mut sec_has_relocs: Vec<bool> = Vec::filled(obj.sections.len(), false);
    for i in 0usize..obj.relocs.len() {
        let rel = obj.relocs[i];
        if (rel.section as usize) >= obj.sections.len() {
            return Result::Err(ObjErr::SectionBounds);
        }
        let r_type = elf_reloc_type(obj.arch, rel.kind)?;
        let mut found_elf_idx: Option<u32> = Option::None;
        for k in 0usize..ordered_sym_indices.len() {
            let orig_idx = ordered_sym_indices[k];
            if obj.symbols[orig_idx].id == rel.sym {
                found_elf_idx = Option::Some(u32::narrow(k + 1usize));
                break;
            }
        }
        let elf_sym_idx = match found_elf_idx {
            Option::Some(idx) => idx,
            Option::None => return Result::Err(ObjErr::MissingSymbol(rel.sym)),
        };
        reloc_elf_types.push(r_type);
        reloc_elf_syms.push(elf_sym_idx);
        sec_has_relocs.update(rel.section as usize, |flag| *flag = true);
    }

    // Pre-compute section-header table indices:
    //   0: SHT_NULL
    //   1..=num_secs: user sections
    //   next: one `.rela<name>` per section with relocs
    //   then: `.symtab`, `.strtab`, `.shstrtab`
    let num_user_secs = obj.sections.len();
    let mut rela_sec_count: usize = 0usize;
    for i in 0usize..num_user_secs {
        if sec_has_relocs[i] {
            rela_sec_count += 1usize;
        }
    }
    let symtab_shndx = 1usize + num_user_secs + rela_sec_count;
    let strtab_shndx = symtab_shndx + 1usize;
    let shstrtab_shndx = strtab_shndx + 1usize;
    let total_shdrs = shstrtab_shndx + 1usize;
    if total_shdrs > (u16::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Build `.shstrtab` and `.strtab` (each begins with NUL byte at index 0).
    let mut shstrtab: Vec<u8> = Vec::new();
    shstrtab.push(0u8);
    let mut strtab: Vec<u8> = Vec::new();
    strtab.push(0u8);

    // Reserve output buffer starting with placeholder 64-byte `Elf64_Ehdr`.
    let mut out: Vec<u8> = Vec::new();
    push_elf64_ehdr(
        &mut out,
        ET_REL,
        elf_machine_for_arch(obj.arch),
        0u64,
        0u64,
        0u64,
        0u16,
        0u16,
        u16::narrow(ELF64_SHDR_SIZE),
        u16::narrow(total_shdrs),
        u16::narrow(shstrtab_shndx),
    );

    let mut shdrs: Vec<ElfShdrDesc> = Vec::with_capacity(total_shdrs);
    // Section 0: SHT_NULL
    shdrs.push(ElfShdrDesc {
        name_off: 0u32,
        sh_type: SHT_NULL,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: 0u64,
        sh_size: 0u64,
        sh_link: 0u32,
        sh_info: 0u32,
        sh_addralign: 0u64,
        sh_entsize: 0u64,
    });

    // Emit user sections 1..=num_user_secs.
    for i in 0usize..num_user_secs {
        let sec = &obj.sections[i];
        let name_off = strtab_add(&mut shstrtab, sec.name.as_bytes())?;
        let (sh_type, sh_flags) = match sec.kind {
            ObjSectionKind::Text => (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR),
            ObjSectionKind::Rodata => (SHT_PROGBITS, SHF_ALLOC),
            ObjSectionKind::Data => (SHT_PROGBITS, SHF_ALLOC | SHF_WRITE),
            ObjSectionKind::Bss => (SHT_NOBITS, SHF_ALLOC | SHF_WRITE),
            ObjSectionKind::DebugSiteMap => (SHT_PROGBITS, 0u64),
        };
        let sec_off = if sec.kind == ObjSectionKind::Bss {
            out.len() as u64
        } else {
            let off = pad_zeros_to_align(&mut out, sec.align)?;
            out.extend_from_slice(sec.bytes.as_slice());
            off
        };
        shdrs.push(ElfShdrDesc {
            name_off,
            sh_type,
            sh_flags,
            sh_addr: 0u64,
            sh_offset: sec_off,
            sh_size: sec.mem_size,
            sh_link: 0u32,
            sh_info: 0u32,
            sh_addralign: sec.align,
            sh_entsize: 0u64,
        });
    }

    // Emit `.rela<sec.name>` sections for each section that has relocations.
    for si in 0usize..num_user_secs {
        if !sec_has_relocs[si] {
            continue;
        }
        let mut rela_name = String::from_str(".rela");
        rela_name.push_str(obj.sections[si].name.as_str());
        let name_off = strtab_add(&mut shstrtab, rela_name.as_bytes())?;
        let rela_off = pad_zeros_to_align(&mut out, 8u64)?;
        let start_len = out.len();
        for ri in 0usize..obj.relocs.len() {
            let rel = obj.relocs[ri];
            if (rel.section as usize) == si {
                let r_info: u64 = ((reloc_elf_syms[ri] as u64) << 32u32) | (reloc_elf_types[ri] as u64);
                push_u64_le(&mut out, rel.offset);
                push_u64_le(&mut out, r_info);
                push_u64_le(&mut out, rel.addend.cast_unsigned());
            }
        }
        let rela_size = (out.len() - start_len) as u64;
        shdrs.push(ElfShdrDesc {
            name_off,
            sh_type: SHT_RELA,
            sh_flags: 0x40u64,
            sh_addr: 0u64,
            sh_offset: rela_off,
            sh_size: rela_size,
            sh_link: u32::narrow(symtab_shndx),
            sh_info: u32::narrow(si + 1usize),
            sh_addralign: 8u64,
            sh_entsize: ELF64_RELA_SIZE,
        });
    }

    // Emit `.symtab` (index 0 is mandatory STN_UNDEF all-zero entry).
    let symtab_name_off = strtab_add(&mut shstrtab, b".symtab")?;
    let symtab_off = pad_zeros_to_align(&mut out, 8u64)?;
    let symtab_start = out.len();
    for _ in 0usize..24usize {
        out.push(0u8);
    }
    for k in 0usize..ordered_sym_indices.len() {
        let sym = &obj.symbols[ordered_sym_indices[k]];
        let st_name = strtab_add(&mut strtab, sym.name.as_bytes())?;
        let st_shndx: u16 = match sym.section {
            Option::Some(sec_i) => u16::narrow((sec_i as usize) + 1usize),
            Option::None => 0u16,
        };
        push_elf64_sym(
            &mut out,
            st_name,
            sym.bind,
            sym.kind,
            st_shndx,
            sym.offset,
            sym.size,
        );
    }
    let symtab_size = (out.len() - symtab_start) as u64;
    shdrs.push(ElfShdrDesc {
        name_off: symtab_name_off,
        sh_type: SHT_SYMTAB,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: symtab_off,
        sh_size: symtab_size,
        sh_link: u32::narrow(strtab_shndx),
        sh_info: u32::narrow(first_nonlocal_elf_idx),
        sh_addralign: 8u64,
        sh_entsize: ELF64_SYM_SIZE,
    });

    // Emit `.strtab`.
    let strtab_name_off = strtab_add(&mut shstrtab, b".strtab")?;
    let strtab_off = out.len() as u64;
    let strtab_size = strtab.len() as u64;
    out.extend_from_slice(strtab.as_slice());
    shdrs.push(ElfShdrDesc {
        name_off: strtab_name_off,
        sh_type: SHT_STRTAB,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: strtab_off,
        sh_size: strtab_size,
        sh_link: 0u32,
        sh_info: 0u32,
        sh_addralign: 1u64,
        sh_entsize: 0u64,
    });

    // Emit `.shstrtab` (must include its own name before finalizing bytes).
    let shstrtab_name_off = strtab_add(&mut shstrtab, b".shstrtab")?;
    let shstrtab_off = out.len() as u64;
    let shstrtab_size = shstrtab.len() as u64;
    out.extend_from_slice(shstrtab.as_slice());
    shdrs.push(ElfShdrDesc {
        name_off: shstrtab_name_off,
        sh_type: SHT_STRTAB,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: shstrtab_off,
        sh_size: shstrtab_size,
        sh_link: 0u32,
        sh_info: 0u32,
        sh_addralign: 1u64,
        sh_entsize: 0u64,
    });

    // Emit 8-byte aligned `Elf64_Shdr` table and patch `e_shoff` in `Elf64_Ehdr` (offset 40).
    let shoff = pad_zeros_to_align(&mut out, 8u64)?;
    for i in 0usize..shdrs.len() {
        let d = &shdrs[i];
        push_elf64_shdr(
            &mut out,
            d.name_off,
            d.sh_type,
            d.sh_flags,
            d.sh_addr,
            d.sh_offset,
            d.sh_size,
            d.sh_link,
            d.sh_info,
            d.sh_addralign,
            d.sh_entsize,
        );
    }
    write_u64_le_at(&mut out, 40usize, shoff);
    Result::Ok(out)
}

/// Serializes a linked static Linux `ElfExecLayout` into little-endian ELF64 `ET_EXEC` executable
/// bytes.
///
/// Emits strictly `PT_LOAD` segments (`W xor X`) plus non-executable `PT_GNU_STACK` with
/// `p_memsz == layout.stack_bytes` (default `DEFAULT_LINUX_STACK_BYTES`), static `.symtab`/`.strtab`,
/// and optional non-loadable `.tactile.sites`; emits ZERO `PT_INTERP`, `PT_DYNAMIC`, `.init_array`,
/// `.fini_array`, or dynamic relocation sections.
pub fn write_elf64_exec(layout: &ElfExecLayout) -> (r: Result<Vec<u8>, ObjErr>) with Alloc
    requires elf_exec_layout_valid(layout)
    ensures match r {
        Result::Ok(bytes) => bytes.len() >= (ELF64_EHDR_SIZE as usize),
        Result::Err(_) => true,
    }
{
    let num_segs = layout.segments.len();
    if num_segs == 0usize {
        return Result::Err(ObjErr::EmptyInput);
    }
    let stack_bytes = if layout.stack_bytes == 0u64 {
        DEFAULT_LINUX_STACK_BYTES
    } else {
        layout.stack_bytes
    };
    if layout.arch == ObjArch::A64 && (layout.entry_vaddr & 3u64) != 0u64 {
        return Result::Err(ObjErr::InvalidLayout);
    }

    // Validate segments, pairwise disjointness, and entry-point containment inside an RX segment.
    let mut entry_in_rx = false;
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        if s.mem_size == 0u64
            || s.file_size > s.mem_size
            || (s.file_size as usize) != s.bytes.len()
        {
            return Result::Err(ObjErr::SectionBounds);
        }
        if !is_pow2_u64(s.align) || s.align < LINUX_PAGE_SIZE {
            return Result::Err(ObjErr::InvalidAlignment(s.align));
        }
        if (s.vaddr % LINUX_PAGE_SIZE) != 0u64 {
            return Result::Err(ObjErr::InvalidLayout);
        }
        let s_end = match s.vaddr.checked_add(s.mem_size) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        if s_end > EXT_STUB_BASE {
            return Result::Err(ObjErr::SectionBounds);
        }
        for j in 0usize..i {
            let o = &layout.segments[j];
            let o_end = o.vaddr + o.mem_size;
            if !(s_end <= o.vaddr || o_end <= s.vaddr) {
                return Result::Err(ObjErr::InvalidLayout);
            }
        }
        if s.perm == SegPerm::RX
            && s.vaddr <= layout.entry_vaddr
            && layout.entry_vaddr <= s_end
            && (s_end - layout.entry_vaddr) >= 4u64
        {
            entry_in_rx = true;
        }
    }
    if !entry_in_rx {
        return Result::Err(ObjErr::InvalidLayout);
    }

    // Enforce static Linux discipline: every symbol must be defined.
    for i in 0usize..layout.symbols.len() {
        if !layout.symbols[i].defined {
            return Result::Err(ObjErr::InvalidLayout);
        }
    }

    // Program header count: one `PT_LOAD` per segment plus one non-executable `PT_GNU_STACK`.
    let phnum = num_segs + 1usize;
    if phnum > (u16::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }
    let phdrs_bytes = match (phnum as u64).checked_mul(ELF64_PHDR_SIZE) {
        Option::Some(v) => v,
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };
    let hdr_end = match ELF64_EHDR_SIZE.checked_add(phdrs_bytes) {
        Option::Some(v) => v,
        Option::None => return Result::Err(ObjErr::SizeOverflow),
    };

    // Assign page-aligned file offsets for all `PT_LOAD` segments so `(vaddr & 0xfff) == (p_offset & 0xfff)`.
    let mut seg_file_offs: Vec<u64> = Vec::with_capacity(num_segs);
    let mut cursor = align_up_u64_checked(hdr_end, LINUX_PAGE_SIZE)?;
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        let placed = if s.file_off >= cursor
            && (s.file_off & 0xfffu64) == (s.vaddr & 0xfffu64)
        {
            s.file_off
        } else {
            align_up_u64_checked(cursor, LINUX_PAGE_SIZE)?
        };
        seg_file_offs.push(placed);
        let seg_end = match placed.checked_add(s.file_size) {
            Option::Some(v) => v,
            Option::None => return Result::Err(ObjErr::SizeOverflow),
        };
        cursor = align_up_u64_checked(seg_end, LINUX_PAGE_SIZE)?;
    }

    // Partition symbols into locals then globals for valid ELF64 `.symtab`.
    let mut ordered_sym_indices: Vec<usize> = Vec::with_capacity(layout.symbols.len());
    for i in 0usize..layout.symbols.len() {
        if layout.symbols[i].bind == ObjSymBind::Local {
            ordered_sym_indices.push(i);
        }
    }
    let first_nonlocal_elf_idx = ordered_sym_indices.len() + 1usize;
    for i in 0usize..layout.symbols.len() {
        if layout.symbols[i].bind == ObjSymBind::Global {
            ordered_sym_indices.push(i);
        }
    }
    if first_nonlocal_elf_idx > (u32::MAX as usize) || ordered_sym_indices.len() >= (u32::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Section table plan:
    //   0: SHT_NULL
    //   1..=num_segs: one PROGBITS section per loadable segment
    //   optional `.tactile.sites` (non-loadable, sh_flags = 0)
    //   `.symtab`, `.strtab`, `.shstrtab`
    let has_dbg = layout.debug_sites.len() > 0usize;
    let dbg_shndx_opt = if has_dbg {
        Option::Some(1usize + num_segs)
    } else {
        Option::None
    };
    let symtab_shndx = 1usize + num_segs + (if has_dbg { 1usize } else { 0usize });
    let strtab_shndx = symtab_shndx + 1usize;
    let shstrtab_shndx = strtab_shndx + 1usize;
    let total_shdrs = shstrtab_shndx + 1usize;
    if total_shdrs > (u16::MAX as usize) {
        return Result::Err(ObjErr::SizeOverflow);
    }

    // Emit ELF64 header (e_shoff patched once section headers are placed).
    let mut out: Vec<u8> = Vec::new();
    push_elf64_ehdr(
        &mut out,
        ET_EXEC,
        elf_machine_for_arch(layout.arch),
        layout.entry_vaddr,
        ELF64_EHDR_SIZE,
        0u64,
        u16::narrow(ELF64_PHDR_SIZE),
        u16::narrow(phnum),
        u16::narrow(ELF64_SHDR_SIZE),
        u16::narrow(total_shdrs),
        u16::narrow(shstrtab_shndx),
    );

    // Emit `PT_LOAD` program headers (strictly `W xor X` via `elf_perm_flags`).
    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        let p_flags = elf_perm_flags(s.perm);
        push_elf64_phdr(
            &mut out,
            PT_LOAD,
            p_flags,
            seg_file_offs[i],
            s.vaddr,
            s.vaddr,
            s.file_size,
            s.mem_size,
            s.align,
        );
    }

    // Emit non-executable `PT_GNU_STACK` carrying the certified stack request.
    push_elf64_phdr(
        &mut out,
        PT_GNU_STACK,
        PF_R | PF_W,
        0u64,
        0u64,
        0u64,
        0u64,
        stack_bytes,
        16u64,
    );

    // Emit loadable segment bytes at their assigned page-aligned file offsets.
    let mut shstrtab: Vec<u8> = Vec::new();
    shstrtab.push(0u8);
    let mut strtab: Vec<u8> = Vec::new();
    strtab.push(0u8);

    let mut shdrs: Vec<ElfShdrDesc> = Vec::with_capacity(total_shdrs);
    shdrs.push(ElfShdrDesc {
        name_off: 0u32,
        sh_type: SHT_NULL,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: 0u64,
        sh_size: 0u64,
        sh_link: 0u32,
        sh_info: 0u32,
        sh_addralign: 0u64,
        sh_entsize: 0u64,
    });

    for i in 0usize..num_segs {
        let s = &layout.segments[i];
        pad_zeros_to_len(&mut out, seg_file_offs[i])?;
        out.extend_from_slice(s.bytes.as_slice());

        let (sec_name, sh_flags): (&[u8], u64) = match s.perm {
            SegPerm::RX => (b".text", SHF_ALLOC | SHF_EXECINSTR),
            SegPerm::R => (b".rodata", SHF_ALLOC),
            SegPerm::RW => (b".data", SHF_ALLOC | SHF_WRITE),
        };
        let name_off = strtab_add(&mut shstrtab, sec_name)?;
        shdrs.push(ElfShdrDesc {
            name_off,
            sh_type: SHT_PROGBITS,
            sh_flags,
            sh_addr: s.vaddr,
            sh_offset: seg_file_offs[i],
            sh_size: s.file_size,
            sh_link: 0u32,
            sh_info: 0u32,
            sh_addralign: s.align,
            sh_entsize: 0u64,
        });
    }

    // Optional non-loadable `.tactile.sites` presentation-only debug section.
    if dbg_shndx_opt.is_some() {
        let name_off = strtab_add(&mut shstrtab, ELF_DEBUG_SITES_SECTION.as_bytes())?;
        let dbg_off = pad_zeros_to_align(&mut out, 8u64)?;
        let dbg_bytes = encode_debug_sites(layout.debug_sites.as_slice());
        let dbg_size = dbg_bytes.len() as u64;
        out.extend_from_slice(dbg_bytes.as_slice());
        shdrs.push(ElfShdrDesc {
            name_off,
            sh_type: SHT_PROGBITS,
            sh_flags: 0u64,
            sh_addr: 0u64,
            sh_offset: dbg_off,
            sh_size: dbg_size,
            sh_link: 0u32,
            sh_info: 0u32,
            sh_addralign: 8u64,
            sh_entsize: 0u64,
        });
    }

    // Emit static `.symtab` (index 0 = STN_UNDEF; every subsequent symbol is defined).
    let symtab_name_off = strtab_add(&mut shstrtab, b".symtab")?;
    let symtab_off = pad_zeros_to_align(&mut out, 8u64)?;
    let symtab_start = out.len();
    for _ in 0usize..24usize {
        out.push(0u8);
    }
    for k in 0usize..ordered_sym_indices.len() {
        let sym = &layout.symbols[ordered_sym_indices[k]];
        let st_name = strtab_add(&mut strtab, sym.name.as_bytes())?;
        let (st_shndx, st_value): (u16, u64) = match sym.section {
            Option::Some(sec_i) => {
                let si = sec_i as usize;
                if si >= num_segs {
                    return Result::Err(ObjErr::SectionBounds);
                }
                let va = match layout.segments[si].vaddr.checked_add(sym.offset) {
                    Option::Some(v) => v,
                    Option::None => return Result::Err(ObjErr::SizeOverflow),
                };
                (u16::narrow(si + 1usize), va)
            }
            // SHN_ABS (0xfff1) for absolute defined symbols with no segment index.
            Option::None => (0xfff1u16, sym.offset),
        };
        push_elf64_sym(
            &mut out,
            st_name,
            sym.bind,
            sym.kind,
            st_shndx,
            st_value,
            sym.size,
        );
    }
    let symtab_size = (out.len() - symtab_start) as u64;
    shdrs.push(ElfShdrDesc {
        name_off: symtab_name_off,
        sh_type: SHT_SYMTAB,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: symtab_off,
        sh_size: symtab_size,
        sh_link: u32::narrow(strtab_shndx),
        sh_info: u32::narrow(first_nonlocal_elf_idx),
        sh_addralign: 8u64,
        sh_entsize: ELF64_SYM_SIZE,
    });

    // Emit `.strtab`.
    let strtab_name_off = strtab_add(&mut shstrtab, b".strtab")?;
    let strtab_off = out.len() as u64;
    let strtab_size = strtab.len() as u64;
    out.extend_from_slice(strtab.as_slice());
    shdrs.push(ElfShdrDesc {
        name_off: strtab_name_off,
        sh_type: SHT_STRTAB,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: strtab_off,
        sh_size: strtab_size,
        sh_link: 0u32,
        sh_info: 0u32,
        sh_addralign: 1u64,
        sh_entsize: 0u64,
    });

    // Emit `.shstrtab`.
    let shstrtab_name_off = strtab_add(&mut shstrtab, b".shstrtab")?;
    let shstrtab_off = out.len() as u64;
    let shstrtab_size = shstrtab.len() as u64;
    out.extend_from_slice(shstrtab.as_slice());
    shdrs.push(ElfShdrDesc {
        name_off: shstrtab_name_off,
        sh_type: SHT_STRTAB,
        sh_flags: 0u64,
        sh_addr: 0u64,
        sh_offset: shstrtab_off,
        sh_size: shstrtab_size,
        sh_link: 0u32,
        sh_info: 0u32,
        sh_addralign: 1u64,
        sh_entsize: 0u64,
    });

    // Emit 8-byte aligned section header table and patch `e_shoff` into `Elf64_Ehdr` (offset 40).
    let shoff = pad_zeros_to_align(&mut out, 8u64)?;
    for i in 0usize..shdrs.len() {
        let d = &shdrs[i];
        push_elf64_shdr(
            &mut out,
            d.name_off,
            d.sh_type,
            d.sh_flags,
            d.sh_addr,
            d.sh_offset,
            d.sh_size,
            d.sh_link,
            d.sh_info,
            d.sh_addralign,
            d.sh_entsize,
        );
    }
    write_u64_le_at(&mut out, 40usize, shoff);
    Result::Ok(out)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `elf_perm_flags` never produces a simultaneously writable and executable (`PF_W | PF_X`) mask.
pub law elf_perm_flags_never_wx(perm: SegPerm)
    ensures (elf_perm_flags(perm) & (PF_W | PF_X)) != (PF_W | PF_X)
    by crush([elf_perm_flags]);

/// Every `SegPerm` encoded by `elf_perm_flags` round-trips identically through the
/// `tcb::spec::obj::elf::decode_elf_perm`.
pub law elf_perm_roundtrips_tcb(perm: SegPerm)
    ensures decode_elf_perm(elf_perm_flags(perm)) == Option::Some(perm)
    by crush([elf_perm_flags, decode_elf_perm]);
