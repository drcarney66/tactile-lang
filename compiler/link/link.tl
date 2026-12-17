//! Untrusted static Linux `ET_EXEC` and macOS `libSystem`/chained-fixup linker (`compiler/link/link.tl`).:
//!
//! - Merges per-crate relocatable objects (`RelocObject`) into either a combined relocatable object
//!   (`link_relocatable`) or a final linked executable (`link_executable`, static Linux `ET_EXEC`
//!   via `compiler::obj::elf` or macOS `MH_EXECUTE` + `LC_DYLD_CHAINED_FIXUPS` via
//!   `compiler::obj::macho`).
//! - Checks 64-bit `FunId` collision-freedom across all linked functions (`check_fun_id_collision_free`),
//!   emitting placements strictly sorted by `FunId` matching `pcb::layout::link::check_placements_sorted`.
//! - Applies range-checked static relocations (`bl`, `adrp`+`add`/`ldr`, x86-64 `PC32`/`PLT32`,
//!   and 64-bit pointer slots) without ever silently masking out-of-range offsets (`tcb::spec::obj::reloc`).
//! - Computes the program's certified `FrameTableX` and static `stack_need` (`NatInf::Fin(bytes)`
//!   on acyclic call graphs, `NatInf::Inf` on recursion or indirect calls).
//! - Because the linker is untrusted, `compiler::link::image` feeds its output to `link_check`,
//!   `data_check`, `door::link`, and `tl-replay --check-exe FILE`.

use compiler::obj::elf::{
    DebugSiteSpan, ELF_DEBUG_SITES_SECTION, ElfExecLayout, ElfExecSegment,
    LINUX_DEFAULT_BASE_VADDR, LINUX_PAGE_SIZE, ObjErr, ObjRelocEntry, ObjSection, ObjSectionKind,
    ObjSymBind, ObjSymKind, ObjSymbol, RelocObject, write_elf64_exec, write_elf64_reloc,
};
use compiler::obj::macho::{
    MACOS_TEXT_BASE_VADDR, MachoExecLayout, MachoFixupKind, MachoFixupSite, MachoSegmentSpec,
    write_macho64_exec, write_macho64_object,
};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use door::types::{ImageHash, ObjHash, SymId};
use ir::dialect::{ExternId, FunId, Tree, TyIx, Val, tree_entries_sorted};
use ir::prog::NatInf;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{i8, i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use machine::a64::frame::{
    FrameEntryX, FrameLayout as A64FrameLayout,
    verify_frame_requires_probe as verify_a64_frame_probe,
};
use machine::a64::trap::ImageTrapSiteX;
use machine::x64::frame::{
    FrameLayout as X64FrameLayout,
    verify_frame_requires_probe as verify_x64_frame_probe,
};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use std::tools::blake3;
use tcb::spec::obj::elf::DEFAULT_LINUX_STACK_BYTES;
use tcb::spec::obj::image::{EXT_STUB_BASE, ObjArch, ObjOs, ranges_disjoint, target_page_size};
use tcb::spec::obj::macho::DEFAULT_MACOS_STACK_BYTES;
use tcb::spec::obj::reloc::{RelocKind, SegPerm};

// ---- Linker Errors & Configuration ------------------------------------------------------------------

/// Errors returned by the untrusted linker during symbol resolution, collision checks, relocation
/// patching, frame-table computation, or final container emission.
#[derive(Clone, Eq)]
pub enum LinkErr {
    /// No input relocatable objects were supplied.
    EmptyInput,
    /// An input object's `ObjArch` disagreed with `LinkConfig.arch`.
    ArchMismatch,
    /// An input object's `ObjOs` disagreed with `LinkConfig.os`.
    OsMismatch,
    /// Two distinct symbols hashed to the same 64-bit `FunId`.
    FunIdCollision {
        /// Colliding 64-bit `FunId`.
        fid: FunId,
        /// First symbol name claiming `fid`.
        first: String,
        /// Second distinct symbol name claiming `fid`.
        second: String,
    },
    /// Two input objects defined the same global symbol name.
    DuplicateSymbol {
        /// Conflicting global symbol name.
        name: String,
    },
    /// A relocation referenced a symbol that remained undefined at final link time.
    UndefinedSymbol {
        /// Missing symbol name.
        name: String,
    },
    /// Static Linux `ET_EXEC` forbids undefined dynamic/extern symbols.
    DisallowedLinuxExtern {
        /// Offending undefined extern symbol name.
        name: String,
    },
    /// The configured entry symbol (`_start` / `_main`) was not defined in an executable segment.
    MissingEntryPoint {
        /// Configured entry symbol name.
        name: String,
    },
    /// A relocation displacement or addend fell outside architectural bounds.
    RelocOutOfRange {
        /// Referenced target symbol identifier.
        sym: SymId,
        /// Static virtual address of the relocation site.
        site_vaddr: u64,
        /// Static virtual address of the resolved target.
        target_vaddr: u64,
        /// Relocation kind whose range check failed.
        kind: RelocKind,
    },
    /// A function's frame layout failed validation (e.g. unprobed `> 4 KiB` frame).
    InvalidFrameTable {
        /// Symbol identifier of the offending function.
        sym: SymId,
    },
    /// Requested stack size was zero or exceeded the `4 GiB` image ceiling (`MAX_REQUESTED_STACK`).
    InvalidStackSize(u64),
    /// Virtual address or segment byte-size calculation overflowed.
    AddressOverflow,
    /// Underlying ELF64 or Mach-O 64 serialization failure.
    ObjectWrite(ObjErr),
}

impl Drop for LinkErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            LinkErr::FunIdCollision { fid: _, first, second } => {
                let _ = (first, second);
            }
            LinkErr::DuplicateSymbol { name }
            | LinkErr::UndefinedSymbol { name }
            | LinkErr::DisallowedLinuxExtern { name }
            | LinkErr::MissingEntryPoint { name } => {
                let _ = name;
            }
            _ => {}
        }
    }
}

/// Configuration controlling static Linux `ET_EXEC` or macOS `MH_EXECUTE` linking.
#[derive(Clone, Eq)]
pub struct LinkConfig {
    /// Target CPU architecture (`A64` or `X64`).
    pub arch: ObjArch,
    /// Target OS loader discipline (`Linux` static `ET_EXEC` or `MacOs` slid `MH_EXECUTE`).
    pub os: ObjOs,
    /// Entry-point symbol name (`"_start"` on Linux, `"__start"` / `"_main"` on macOS).
    pub entry_symbol: String,
    /// Requested main-thread stack size embedded in the image (`PT_GNU_STACK` / `LC_MAIN`).
    pub requested_stack_bytes: u64,
    /// Static unslid virtual base address (`LINUX_DEFAULT_BASE_VADDR` or `MACOS_TEXT_BASE_VADDR`).
    pub base_vaddr: u64,
    /// Whether to emit the presentation-only `(fun, site) -> SourceSpan` debug table outside.
    pub emit_debug_sites: bool,
}

impl Drop for LinkConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkConfig {
            arch: _,
            os: _,
            entry_symbol,
            requested_stack_bytes: _,
            base_vaddr: _,
            emit_debug_sites: _,
        } = self;
        let _ = entry_symbol;
    }
}

impl LinkConfig {
    /// Canonical default static Linux `ET_EXEC` link configuration (`8 MiB` stack, `0x40_0000` base).
    pub fn default_linux(arch: ObjArch) -> (cfg: LinkConfig) with Alloc
        ensures cfg.arch == arch
            && cfg.os == ObjOs::Linux
            && cfg.requested_stack_bytes == DEFAULT_LINUX_STACK_BYTES
            && cfg.base_vaddr == LINUX_DEFAULT_BASE_VADDR
    {
        LinkConfig {
            arch,
            os: ObjOs::Linux,
            entry_symbol: String::from_str("_start"),
            requested_stack_bytes: DEFAULT_LINUX_STACK_BYTES,
            base_vaddr: LINUX_DEFAULT_BASE_VADDR,
            emit_debug_sites: true,
        }
    }

    /// Canonical default macOS `MH_EXECUTE` link configuration (`8 MiB` stack, `0x1_0000_0000` base).
    pub fn default_macos(arch: ObjArch) -> (cfg: LinkConfig) with Alloc
        ensures cfg.arch == arch
            && cfg.os == ObjOs::MacOs
            && cfg.requested_stack_bytes == DEFAULT_MACOS_STACK_BYTES
            && cfg.base_vaddr == MACOS_TEXT_BASE_VADDR
    {
        LinkConfig {
            arch,
            os: ObjOs::MacOs,
            entry_symbol: String::from_str("__start"),
            requested_stack_bytes: DEFAULT_MACOS_STACK_BYTES,
            base_vaddr: MACOS_TEXT_BASE_VADDR,
            emit_debug_sites: true,
        }
    }
}

// ---- Linked Segments, Symbols, Fixups, Relocs, Placements, Constants, FrameTable --------------------

/// One finalized loadable segment inside a linked executable image.
#[derive(Clone, Eq)]
pub struct LinkedSegment {
    /// Segment name (`".text"`, `".rodata"`, `"__TEXT"`, `"__DATA"`, ..).
    pub name: String,
    /// Unslid static virtual base address (page-aligned).
    pub vaddr: u64,
    /// File byte offset inside `LinkedOutput.exe_bytes`.
    pub file_off: u64,
    /// Initialized byte length (`file_size == bytes.len()`).
    pub file_size: u64,
    /// Total virtual memory length (`file_size <= mem_size`).
    pub mem_size: u64,
    /// Segment page alignment (`4096` or `16384`).
    pub align: u64,
    /// Non-WX runtime memory permissions (`RX`, `R`, or `RW`).
    pub perm: SegPerm,
    /// Final patched segment bytes.
    pub bytes: Vec<u8>,
}

impl Drop for LinkedSegment {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkedSegment {
            name,
            vaddr: _,
            file_off: _,
            file_size: _,
            mem_size: _,
            align: _,
            perm: _,
            bytes,
        } = self;
        let _ = (name, bytes);
    }
}

/// One resolved symbol-table entry in a linked executable.
#[derive(Clone, Eq)]
pub struct LinkedSymbol {
    /// Dense symbol-table identifier (`SymId`).
    pub id: SymId,
    /// Linker symbol name.
    pub name: String,
    /// Defining segment index in `LinkedOutput.segments` (`0` if undefined macOS extern).
    pub seg_idx: u32,
    /// Byte offset within `seg_idx` (`0` if undefined).
    pub off: u64,
    /// Unslid static virtual address (`seg.vaddr + off`, or `0` if undefined).
    pub vaddr: u64,
    /// Byte span of the defined symbol.
    pub size: u64,
    /// Whether this symbol is defined inside the linked image.
    pub defined: bool,
    /// Whether this symbol denotes executable code (`true`) rather than data (`false`).
    pub is_code: bool,
    /// Associated internal Tactile `FunId`, if any.
    pub fun_id: Option<FunId>,
    /// Associated imported `ExternId`, if any.
    pub ext_id: Option<ExternId>,
}

impl Drop for LinkedSymbol {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkedSymbol {
            id: _,
            name,
            seg_idx: _,
            off: _,
            vaddr: _,
            size: _,
            defined: _,
            is_code: _,
            fun_id: _,
            ext_id: _,
        } = self;
        let _ = name;
    }
}

/// One finalized macOS load-time fixup recorded for both `write_macho64_exec` and `pcb::link_check`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum LinkedFixup {
    /// 64-bit chained rebase at `(seg_idx, off)` targeting unslid `target_vaddr`.
    Rebase64 {
        /// Writable `RW` segment index.
        seg_idx: u32,
        /// Byte offset inside `seg_idx`.
        off: u64,
        /// Unslid virtual address of the slot (`seg.vaddr + off`).
        vaddr: u64,
        /// Unslid target virtual address.
        target_vaddr: u64,
    },
    /// 64-bit chained bind at `(seg_idx, off)` targeting imported `libSystem` extern `(sym, ext)`.
    Bind64 {
        /// Writable `RW` segment index.
        seg_idx: u32,
        /// Byte offset inside `seg_idx`.
        off: u64,
        /// Unslid virtual address of the slot (`seg.vaddr + off`).
        vaddr: u64,
        /// Undefined extern symbol identifier.
        sym: SymId,
        /// Core `ExternId` matching `pcb::layout::isa::Fixup::Bind64`.
        ext: ExternId,
    },
}

/// One finalized relocation record retained as witness input for `pcb::layout::link::link_check`.
#[derive(Copy, Clone, Eq, Hash)]
pub struct LinkedReloc {
    /// Segment index containing the patched instruction or 64-bit pointer slot.
    pub seg_idx: u32,
    /// Byte offset inside `seg_idx`.
    pub off: u64,
    /// Relocation kind patched by the linker.
    pub kind: RelocKind,
    /// Byte delta from an A64 `adrp` instruction to its paired `add`/`ldr` (`0` for non-pairs).
    pub pair_delta_bytes: u32,
    /// Referenced symbol identifier in `LinkedOutput.symbols`.
    pub target: SymId,
    /// Byte addend applied to the target symbol address.
    pub addend: u64,
    /// Optional index into `LinkedOutput.fixups` for macOS `Abs64` chained fixups.
    pub fixup_idx: Option<u32>,
}

/// Placement of one certified function's relocatable code slice inside the linked `RX` segment
/// (mirrors `pcb::layout::link::FunPlacement`).
#[derive(Clone, Eq)]
pub struct LinkedPlacement {
    /// Certified 64-bit function identifier (strictly sorted & collision-free across placements).
    pub fid: FunId,
    /// Symbol-table identifier for this function.
    pub sym_id: SymId,
    /// Executable (`RX`) segment index in `LinkedOutput.segments`.
    pub seg_idx: u32,
    /// Starting byte offset of the function's code slice within `seg_idx`.
    pub code_off: u64,
    /// Byte length of the function's code slice.
    pub code_len: u64,
    /// Exact original relocatable object slice bytes verified by `layout_check` before linking.
    pub obj_slice_bytes: Vec<u8>,
}

impl Drop for LinkedPlacement {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkedPlacement {
            fid: _,
            sym_id: _,
            seg_idx: _,
            code_off: _,
            code_len: _,
            obj_slice_bytes,
        } = self;
        let _ = obj_slice_bytes;
    }
}

/// One placed constant literal recorded as witness input for `pcb::layout::data::data_check`.
#[derive(Clone, Eq)]
pub struct LinkedConst {
    /// Symbol-table identifier naming this constant in `LinkedOutput.symbols`.
    pub sym_id: SymId,
    /// Segment index holding the constant's bytes.
    pub seg_idx: u32,
    /// Byte offset inside `seg_idx`.
    pub off: u64,
    /// Topological type index of the constant in `LayoutTable`.
    pub ty: TyIx,
    /// Core `Val` literal represented by the segment bytes.
    pub val: Val,
    /// Whether this constant must reside in an immutable read-only (`R`) segment.
    pub require_read_only: bool,
    /// Optional index into `LinkedOutput.fixups` when the constant holds a macOS pointer.
    pub ptr_fixup_idx: Option<u32>,
}

impl Drop for LinkedConst {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkedConst {
            sym_id: _,
            seg_idx: _,
            off: _,
            ty: _,
            val,
            require_read_only: _,
            ptr_fixup_idx: _,
        } = self;
        let _ = val;
    }
}

/// Executable mirror of `pcb::top::FrameTable` printed alongside `exe_satisfies`.
///
/// Field layout matches `pcb::top::FrameTable` 1-to-1 in exact order (`entries`, `entry_sym`,
/// `max_tiers`) so `#[derive(Quote)]` verifies shape fidelity and emits a balanced `Tree` literal.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::top::FrameTable)]
pub struct FrameTableX {
    /// Certified stack-frame entries keyed by `SymId` (`Tree<SymId, FrameEntryX>`).
    pub entries: Tree<SymId, FrameEntryX>,
    /// Entry-point symbol (`_start` or `main`).
    pub entry_sym: SymId,
    /// Maximum call-graph traversal bound used for acyclic frame summation.
    pub max_tiers: u32,
}

impl Drop for FrameTableX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FrameTableX { entries, entry_sym: _, max_tiers: _ } = self;
        let _ = entries;
    }
}

impl FrameTableX {
    /// Creates an empty `FrameTableX` rooted at `entry_sym` with tier bound `max_tiers`.
    pub fn new(entry_sym: SymId, max_tiers: u32) -> (t: FrameTableX)
        ensures t.len() == 0usize
            && t.entry_sym == entry_sym
            && t.max_tiers == max_tiers
            && tree_entries_sorted(t.entries.view())
    {
        FrameTableX {
            entries: Tree::new(),
            entry_sym,
            max_tiers,
        }
    }

    /// Number of function/extern frame entries recorded in `self`.
    pub fn len(&self) -> (n: usize)
        ensures n == self.entries.len()
    {
        self.entries.len()
    }
}

/// Complete output of `link_executable`: final container bytes, `ImageHash`, segments, symbols,
/// relocations, fixups, collision-free `FunId` placements, constant descriptors, trap sites,
/// certified `FrameTableX`, and computed `stack_need`.
#[derive(Clone, Eq)]
pub struct LinkedOutput {
    /// Target CPU architecture.
    pub arch: ObjArch,
    /// Target OS container format (`Linux` static `ET_EXEC` or `MacOs` `MH_EXECUTE`).
    pub os: ObjOs,
    /// Ordered, page-aligned, non-overlapping loadable segments.
    pub segments: Vec<LinkedSegment>,
    /// Final symbol table.
    pub symbols: Vec<LinkedSymbol>,
    /// Final macOS chained fixups (always empty on Linux static `ET_EXEC`).
    pub fixups: Vec<LinkedFixup>,
    /// Final relocation witness records for `pcb::layout::link::link_check`.
    pub relocs: Vec<LinkedReloc>,
    /// Certified function placements strictly sorted by `FunId` (collision-free).
    pub placements: Vec<LinkedPlacement>,
    /// Placed constant literals for `pcb::layout::data::data_check`.
    pub consts: Vec<LinkedConst>,
    /// Final static `vaddr`-keyed PC-to-`(fun, site)` trap site table.
    pub trap_sites: Vec<ImageTrapSiteX>,
    /// Certified `FrameTableX` printed alongside `exe_satisfies`.
    pub frames: FrameTableX,
    /// Computed worst-case call-tree stack bytes from entry (`NatInf::Inf` if recursive/indirect).
    pub stack_need: NatInf,
    /// Requested main-thread stack size embedded in the executable header.
    pub requested_stack: u64,
    /// Executable segment index of the entry point.
    pub entry_seg: u32,
    /// Byte offset of the entry point inside `entry_seg`.
    pub entry_off: u64,
    /// Unslid static virtual address of the entry point (`segments[entry_seg].vaddr + entry_off`).
    pub entry_vaddr: u64,
    /// Final serialized ELF64 `ET_EXEC` or Mach-O 64 `MH_EXECUTE` executable file bytes.
    pub exe_bytes: Vec<u8>,
    /// Canonical BLAKE3 `ImageHash` of `exe_bytes` (`store` `ObjectKind::Image`).
    pub image_hash: ImageHash,
    /// Presentation-only `(fun, site) -> SourceSpan` debug records outside the `Image`.
    pub debug_sites: Vec<DebugSiteSpan>,
}

impl Drop for LinkedOutput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkedOutput {
            arch: _,
            os: _,
            segments,
            symbols,
            fixups,
            relocs,
            placements,
            consts,
            trap_sites,
            frames,
            stack_need: _,
            requested_stack: _,
            entry_seg: _,
            entry_off: _,
            entry_vaddr: _,
            exe_bytes,
            image_hash: _,
            debug_sites,
        } = self;
        let _ = (
            segments,
            symbols,
            fixups,
            relocs,
            placements,
            consts,
            trap_sites,
            frames,
            exe_bytes,
            debug_sites,
        );
    }
}

// ---- Ghost Linker Invariants (`FunId` Collision Freedom, Linux Static Discipline) -------------------

/// Ghost predicate asserting that `placements` is strictly sorted in ascending `FunId` order,
/// establishing pairwise 64-bit `FunId` collision-freedom.
pub open(pub) ghost fn placements_sorted_unique(placements: Seq<LinkedPlacement>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < placements.len())
            ==> placements.index_at(i).fid.0 < placements.index_at(j).fid.0
    }
}

/// Ghost validity predicate for a finalized `LinkedOutput`: non-empty page-aligned disjoint
/// segments below `EXT_STUB_BASE`, `RX` entry point, positive `requested_stack`, strictly static
/// Linux `ET_EXEC` (zero fixups and zero undefined symbols), and collision-free sorted placements.
pub open(pub) ghost fn linked_output_valid(out: &LinkedOutput) -> Prop {
    let pg = target_page_size(out.arch, out.os) as Nat;
    let segs = out.segments.view();
    let syms = out.symbols.view();
    segs.len() > 0
        && out.requested_stack > 0u64
        && (out.entry_seg as Nat) < segs.len()
        && segs.index_at(out.entry_seg as Nat).perm == SegPerm::RX
        && (out.entry_vaddr as Nat)
            == (segs.index_at(out.entry_seg as Nat).vaddr as Nat) + (out.entry_off as Nat)
        && forall i in 0..segs.len() {
            let s = segs.index_at(i);
            s.mem_size > 0u64
                && s.file_size <= s.mem_size
                && (s.file_size as Nat) == s.bytes.view().len()
                && ((s.vaddr as Nat) % pg) == 0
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
        && (out.os != ObjOs::Linux
            || (out.fixups.view().len() == 0
                && forall k in 0..syms.len() {
                    syms.index_at(k).defined
                }))
        && placements_sorted_unique(out.placements.view())
        && tree_entries_sorted(out.frames.entries.view())
}

// ---- Internal Linker Constants & Helpers ------------------------------------------------------------

/// Maximum certified main-thread stack request (`4 GiB`, matching `pcb::top::MAX_REQUESTED_STACK`).
const MAX_REQUESTED_STACK_BYTES: u64 = 0x1_0000_0000u64;

/// Reserved prefix bytes at offset 0 of macOS `__TEXT` for `mach_header_64` + load commands.
const MACOS_TEXT_HDR_RESERVE: u64 = 4096u64;

/// Returns `true` iff `n` is a non-zero power of two.
fn is_pow2_u64(n: u64) -> bool {
    n > 0u64 && (n & (n - 1u64)) == 0u64
}

/// Checked alignment rounding `align_up(val, align)` in `u64`.
fn align_up_u64(val: u64, align: u64) -> (r: Result<u64, LinkErr>) {
    if !is_pow2_u64(align) {
        return Result::Err(LinkErr::AddressOverflow);
    }
    let mask = align - 1u64;
    match val.checked_add(mask) {
        Option::Some(sum) => Result::Ok(sum & !mask),
        Option::None => Result::Err(LinkErr::AddressOverflow),
    }
}

/// Computes exact signed difference `(a as Int) - (b as Int)` as `Option<i64>` without overflow.
fn signed_diff_u64(a: u64, b: u64) -> Option<i64> {
    if a >= b {
        let diff = a - b;
        if diff <= 0x7fff_ffff_ffff_ffffu64 {
            Option::Some(diff.cast_signed())
        } else {
            Option::None
        }
    } else {
        let diff = b - a;
        if diff <= 0x8000_0000_0000_0000u64 {
            Option::Some(diff.wrapping_neg().cast_signed())
        } else {
            Option::None
        }
    }
}

/// Computes `base + addend` in `u64` without overflow or underflow.
fn add_u64_i64_checked(base: u64, addend: i64) -> Option<u64> {
    if addend >= 0i64 {
        base.checked_add(addend.cast_unsigned())
    } else {
        let mag = addend.wrapping_neg().cast_unsigned();
        base.checked_sub(mag)
    }
}

/// Pads `buf` up to `align` using A64 `nop` (`0xd503_201f`), x86-64 `nop` (`0x90`), or zeros.
fn pad_section_bytes(buf: &mut Vec<u8>, align: u64, is_code: bool, arch: ObjArch) -> (r: Result<u64, LinkErr>)
    with Alloc
{
    let cur = buf.len() as u64;
    let target = align_up_u64(cur, align)?;
    let pad = target - cur;
    if pad > (usize::MAX as u64) {
        return Result::Err(LinkErr::AddressOverflow);
    }
    let pad_u = usize::narrow(pad);
    if is_code && arch == ObjArch::A64 {
        let nops = pad_u / 4usize;
        for _ in 0usize..nops {
            buf.push(0x1fu8);
            buf.push(0x20u8);
            buf.push(0x03u8);
            buf.push(0xd5u8);
        }
        let rem = pad_u % 4usize;
        for _ in 0usize..rem {
            buf.push(0u8);
        }
    } else if is_code && arch == ObjArch::X64 {
        for _ in 0usize..pad_u {
            buf.push(0x90u8);
        }
    } else {
        for _ in 0usize..pad_u {
            buf.push(0u8);
        }
    }
    Result::Ok(target)
}

/// Binary-search lookup of `sym` in a strictly `SymId`-sorted slice of `(SymId, FrameEntryX)`.
fn find_frame_index(entries: &[(SymId, FrameEntryX)], sym: SymId) -> Option<usize> {
    let mut lo: usize = 0usize;
    let mut hi: usize = entries.len();
    while lo < hi
        decreases hi - lo
    {
        let mid = lo + ((hi - lo) / 2usize);
        let k = entries[mid].0.0;
        if k == sym.0 {
            return Option::Some(mid);
        } else if k < sym.0 {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    Option::None
}

/// Explicit stack frame used by iterative DFS in `compute_stack_need`.
#[derive(Copy, Clone, Eq)]
struct StackNeedDfsFrame {
    node_idx: usize,
    next_callee: usize,
    max_child: NatInf,
}

/// Binary-sorted insertion helper for `(SymId, FrameEntryX)` rejecting duplicate `SymId`s.
fn sort_and_dedup_frame_entries(
    mut entries: Vec<(SymId, FrameEntryX)>,
) -> (r: Result<Tree<SymId, FrameEntryX>, LinkErr>) with Alloc
    ensures match r {
        Result::Ok(t) => t.len() == entries.len() && tree_entries_sorted(t.view()),
        Result::Err(_) => true,
    }
{
    for i in 1usize..entries.len() {
        let mut k = i;
        while k > 0usize && entries[k - 1usize].0.0 > entries[k].0.0
            decreases k
        {
            entries.swap(k - 1usize, k);
            k -= 1usize;
        }
    }
    for i in 1usize..entries.len() {
        if entries[i - 1usize].0.0 == entries[i].0.0 {
            return Result::Err(LinkErr::InvalidFrameTable { sym: entries[i].0 });
        }
    }
    Result::Ok(Tree::from_sorted(entries))
}

/// Encodes presentation-only debug sites into `.tactile.sites` bytes when emitting combined objects.
fn encode_debug_sites_local(sites: &[DebugSiteSpan]) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::new();
    out.push(b'T');
    out.push(b'L');
    out.push(b'S');
    out.push(b'T');
    let ver: u32 = 1u32;
    out.push(u8::truncate(ver));
    out.push(u8::truncate(ver >> 8u32));
    out.push(u8::truncate(ver >> 16u32));
    out.push(u8::truncate(ver >> 24u32));
    let cnt: u32 = u32::truncate(sites.len());
    out.push(u8::truncate(cnt));
    out.push(u8::truncate(cnt >> 8u32));
    out.push(u8::truncate(cnt >> 16u32));
    out.push(u8::truncate(cnt >> 24u32));
    for i in 0usize..sites.len() {
        let s = sites[i];
        let fid_raw = s.fun.raw();
        for b in 0u32..8u32 {
            out.push(u8::truncate(fid_raw >> (b * 8u32)));
        }
        for b in 0u32..4u32 {
            out.push(u8::truncate(s.site >> (b * 8u32)));
        }
        for b in 0u32..4u32 {
            out.push(u8::truncate(s.pc_off >> (b * 8u32)));
        }
        out.extend_from_slice(s.span.file.as_bytes().as_slice());
        for b in 0u32..4u32 {
            out.push(u8::truncate(s.span.line >> (b * 8u32)));
        }
        for b in 0u32..4u32 {
            out.push(u8::truncate(s.span.col >> (b * 8u32)));
        }
        for b in 0u32..4u32 {
            out.push(u8::truncate(s.span.len >> (b * 8u32)));
        }
    }
    out
}

/// Maps an `ObjSectionKind` to its canonical loadable bucket (`0 = RX`, `1 = R`, `2 = RW`, `None = Debug`).
fn loadable_bucket(kind: ObjSectionKind) -> Option<usize> {
    match kind {
        ObjSectionKind::Text => Option::Some(0usize),
        ObjSectionKind::Rodata => Option::Some(1usize),
        ObjSectionKind::Data | ObjSectionKind::Bss => Option::Some(2usize),
        ObjSectionKind::DebugSiteMap => Option::None,
    }
}

/// Internal record used while checking 64-bit `FunId` collision-freedom.
struct FunIdCheckRec {
    fid: FunId,
    sym_id: SymId,
    name: String,
}

impl Drop for FunIdCheckRec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunIdCheckRec { fid: _, sym_id: _, name } = self;
        let _ = name;
    }
}

// ---- Linker Entry Points (`FunId` Collision Check, `FrameTable`, `stack_need`, Patching, Link) ------

/// Verifies 64-bit `FunId` collision-freedom across all input relocatable objects,
/// returning all defined `(FunId, SymId)` pairs in strictly ascending `FunId`
/// order or `LinkErr::FunIdCollision` if two distinct symbols share a 64-bit `FunId`.
pub fn check_fun_id_collision_free(
    objects: &[RelocObject],
) -> (r: Result<Vec<(FunId, SymId)>, LinkErr>) with Alloc
    ensures match r {
        Result::Ok(pairs) => forall i: Nat, j: Nat {
            (i < j && j < pairs.view().len())
                ==> pairs.view().index_at(i).0.0 < pairs.view().index_at(j).0.0
        },
        Result::Err(_) => true,
    }
{
    let mut recs: Vec<FunIdCheckRec> = Vec::new();
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for si in 0usize..obj.symbols.len() {
            let sym = &obj.symbols[si];
            if sym.defined {
                match sym.fun_id {
                    Option::Some(fid) => {
                        recs.push(FunIdCheckRec {
                            fid,
                            sym_id: sym.id,
                            name: sym.name.clone(),
                        });
                    }
                    Option::None => {}
                }
            }
        }
    }

    // Sort `recs` by ascending `fid.0`.
    for i in 1usize..recs.len() {
        let mut k = i;
        while k > 0usize && recs[k - 1usize].fid.0 > recs[k].fid.0
            decreases k
        {
            recs.swap(k - 1usize, k);
            k -= 1usize;
        }
    }

    // Scan adjacent entries for 64-bit `FunId` collisions or duplicate definitions.
    for i in 1usize..recs.len() {
        if recs[i - 1usize].fid.0 == recs[i].fid.0 {
            if recs[i - 1usize].name != recs[i].name {
                return Result::Err(LinkErr::FunIdCollision {
                    fid: recs[i].fid,
                    first: recs[i - 1usize].name.clone(),
                    second: recs[i].name.clone(),
                });
            }
            return Result::Err(LinkErr::DuplicateSymbol {
                name: recs[i].name.clone(),
            });
        }
    }

    let mut pairs: Vec<(FunId, SymId)> = Vec::with_capacity(recs.len());
    for i in 0usize..recs.len() {
        pairs.push((recs[i].fid, recs[i].sym_id));
    }
    Result::Ok(pairs)
}

/// Builds the program's `FrameTableX` from certified A64 function frame layouts and declared extern
/// stack bounds, refusing any unprobed `> 4 KiB` frame.
pub fn compute_frame_table_a64(
    entry_sym: SymId,
    a64_frames: &[(SymId, A64FrameLayout, Vec<SymId>, bool)],
    extern_bounds: &[(SymId, u32)],
) -> (r: Result<FrameTableX, LinkErr>) with Alloc
    ensures match r {
        Result::Ok(ft) => ft.entry_sym == entry_sym
            && ft.len() == a64_frames.len() + extern_bounds.len()
            && tree_entries_sorted(ft.entries.view()),
        Result::Err(_) => true,
    }
{
    let total_len = match a64_frames.len().checked_add(extern_bounds.len()) {
        Option::Some(v) => v,
        Option::None => return Result::Err(LinkErr::AddressOverflow),
    };
    if total_len > (u32::MAX as usize) {
        return Result::Err(LinkErr::AddressOverflow);
    }

    let mut entries: Vec<(SymId, FrameEntryX)> = Vec::with_capacity(total_len);
    for i in 0usize..a64_frames.len() {
        let sym = a64_frames[i].0;
        let fl = &a64_frames[i].1;
        let callees = &a64_frames[i].2;
        let has_indirect = a64_frames[i].3;

        // Enforce 16-byte alignment and mandatory > 4 KiB stack-probe rule.
        match verify_a64_frame_probe(fl.frame_bytes, fl.has_probe) {
            Result::Ok(()) => {}
            Result::Err(_) => return Result::Err(LinkErr::InvalidFrameTable { sym }),
        }
        if fl.is_frameless_leaf && fl.frame_bytes != 0u32 {
            return Result::Err(LinkErr::InvalidFrameTable { sym });
        }
        for si in 0usize..fl.slots.len() {
            let sl = fl.slots[si];
            if sl.size == 0u32 || ((sl.offset as u64) + (sl.size as u64)) > (fl.frame_bytes as u64) {
                return Result::Err(LinkErr::InvalidFrameTable { sym });
            }
        }
        entries.push((
            sym,
            FrameEntryX {
                sym,
                frame_bytes: fl.frame_bytes,
                callees: callees.clone(),
                has_indirect_call: has_indirect,
            },
        ));
    }

    for i in 0usize..extern_bounds.len() {
        let (sym, bound) = extern_bounds[i];
        entries.push((
            sym,
            FrameEntryX {
                sym,
                frame_bytes: bound,
                callees: Vec::new(),
                has_indirect_call: false,
            },
        ));
    }

    let tree = sort_and_dedup_frame_entries(entries)?;
    Result::Ok(FrameTableX {
        entries: tree,
        entry_sym,
        max_tiers: u32::narrow(total_len),
    })
}

/// Builds the program's `FrameTableX` from certified x86-64 SysV function frame layouts and declared
/// extern stack bounds, refusing any unprobed `> 4 KiB` frame.
pub fn compute_frame_table_x64(
    entry_sym: SymId,
    x64_frames: &[(SymId, X64FrameLayout, Vec<SymId>, bool)],
    extern_bounds: &[(SymId, u32)],
) -> (r: Result<FrameTableX, LinkErr>) with Alloc
    ensures match r {
        Result::Ok(ft) => ft.entry_sym == entry_sym
            && ft.len() == x64_frames.len() + extern_bounds.len()
            && tree_entries_sorted(ft.entries.view()),
        Result::Err(_) => true,
    }
{
    let total_len = match x64_frames.len().checked_add(extern_bounds.len()) {
        Option::Some(v) => v,
        Option::None => return Result::Err(LinkErr::AddressOverflow),
    };
    if total_len > (u32::MAX as usize) {
        return Result::Err(LinkErr::AddressOverflow);
    }

    let mut entries: Vec<(SymId, FrameEntryX)> = Vec::with_capacity(total_len);
    for i in 0usize..x64_frames.len() {
        let sym = x64_frames[i].0;
        let fl = &x64_frames[i].1;
        let callees = &x64_frames[i].2;
        let has_indirect = x64_frames[i].3;

        if fl.is_frameless_leaf {
            if fl.frame_bytes != 0u32 || fl.pushed_callee_bytes != 0u32 {
                return Result::Err(LinkErr::InvalidFrameTable { sym });
            }
        } else {
            // Enforce SysV 16-byte call alignment and mandatory > 4 KiB stack-probe rule.
            match verify_x64_frame_probe(fl.frame_bytes, fl.pushed_callee_bytes, fl.has_probe) {
                Result::Ok(()) => {}
                Result::Err(_) => return Result::Err(LinkErr::InvalidFrameTable { sym }),
            }
        }
        if fl.uses_red_zone && (!fl.is_frameless_leaf || fl.outgoing_arg_bytes != 0u32) {
            return Result::Err(LinkErr::InvalidFrameTable { sym });
        }
        let slot_cap: u64 = if fl.uses_red_zone { 128u64 } else { fl.frame_bytes as u64 };
        for si in 0usize..fl.slots.len() {
            let sl = fl.slots[si];
            if sl.size == 0u32 || ((sl.offset as u64) + (sl.size as u64)) > slot_cap {
                return Result::Err(LinkErr::InvalidFrameTable { sym });
            }
        }
        let total_u64: u64 = 8u64 + (fl.pushed_callee_bytes as u64) + (fl.frame_bytes as u64);
        if total_u64 > (u32::MAX as u64) {
            return Result::Err(LinkErr::InvalidFrameTable { sym });
        }
        entries.push((
            sym,
            FrameEntryX {
                sym,
                frame_bytes: u32::narrow(total_u64),
                callees: callees.clone(),
                has_indirect_call: has_indirect,
            },
        ));
    }

    for i in 0usize..extern_bounds.len() {
        let (sym, bound) = extern_bounds[i];
        entries.push((
            sym,
            FrameEntryX {
                sym,
                frame_bytes: bound,
                callees: Vec::new(),
                has_indirect_call: false,
            },
        ));
    }

    let tree = sort_and_dedup_frame_entries(entries)?;
    Result::Ok(FrameTableX {
        entries: tree,
        entry_sym,
        max_tiers: u32::narrow(total_len),
    })
}

/// Computes worst-case call-tree stack consumption `stack_need` from `entry_sym` over `frames`,
/// returning `NatInf::Inf` whenever any reachable path recurses, calls indirectly, or lacks a
/// frame entry (mirroring `tcb::spec::top::stack_need`).
pub fn compute_stack_need(frames: &FrameTableX, entry_sym: SymId) -> (need: NatInf) with Alloc
    requires tree_entries_sorted(frames.entries.view())
    ensures frames.len() == 0usize ==> need == NatInf::Inf
{
    let slice = frames.entries.as_slice();
    let n = slice.len();
    if n == 0usize {
        return NatInf::Inf;
    }
    let entry_idx = match find_frame_index(slice, entry_sym) {
        Option::Some(idx) => idx,
        Option::None => return NatInf::Inf,
    };
    if slice[entry_idx].1.has_indirect_call {
        return NatInf::Inf;
    }

    // Count total outgoing call edges to bound iterative post-order DFS linearly in `O(V + E)`.
    let mut total_edges: usize = 0usize;
    for i in 0usize..n {
        total_edges = match total_edges.checked_add(slice[i].1.callees.len()) {
            Option::Some(v) => v,
            Option::None => return NatInf::Inf,
        };
    }
    let mut fuel: usize = match total_edges.checked_add(n) {
        Option::Some(v1) => match v1.checked_add(n) {
            Option::Some(v2) => match v2.checked_add(1usize) {
                Option::Some(v3) => v3,
                Option::None => return NatInf::Inf,
            },
            Option::None => return NatInf::Inf,
        },
        Option::None => return NatInf::Inf,
    };

    // 3-color memoized DFS: 0 = unvisited, 1 = on active call stack (cycle!), 2 = finished.
    let mut color: Vec<u8> = Vec::filled(n, 0u8);
    let mut memo: Vec<NatInf> = Vec::filled(n, NatInf::Fin(0u64));
    let mut stack: Vec<StackNeedDfsFrame> = Vec::new();

    color.update(entry_idx, |c| *c = 1u8);
    stack.push(StackNeedDfsFrame {
        node_idx: entry_idx,
        next_callee: 0usize,
        max_child: NatInf::Fin(0u64),
    });

    while stack.len() > 0usize && fuel > 0usize
        decreases fuel
    {
        fuel -= 1usize;
        let top_pos = stack.len() - 1usize;
        let cur = stack[top_pos];
        let fe = &slice[cur.node_idx].1;

        if cur.next_callee < fe.callees.len() {
            // Enforce `max_tiers` depth bound when descending into callees.
            let depth_u64 = (stack.len() - 1usize) as u64;
            if depth_u64 >= (frames.max_tiers as u64) {
                return NatInf::Inf;
            }
            let callee_sym = fe.callees[cur.next_callee];
            stack.update(top_pos, |fr| fr.next_callee += 1usize);

            let c_idx = match find_frame_index(slice, callee_sym) {
                Option::Some(idx) => idx,
                Option::None => return NatInf::Inf,
            };
            let c_color = color[c_idx];
            if c_color == 1u8 {
                // Cycle detected on reachable call graph -> unbounded stack need.
                return NatInf::Inf;
            } else if c_color == 2u8 {
                let c_need = memo[c_idx];
                if !c_need.is_finite() {
                    return NatInf::Inf;
                }
                stack.update(top_pos, |fr| fr.max_child = fr.max_child.max(c_need));
            } else {
                if slice[c_idx].1.has_indirect_call {
                    return NatInf::Inf;
                }
                color.update(c_idx, |c| *c = 1u8);
                stack.push(StackNeedDfsFrame {
                    node_idx: c_idx,
                    next_callee: 0usize,
                    max_child: NatInf::Fin(0u64),
                });
            }
        } else {
            let u_need = NatInf::Fin(fe.frame_bytes as u64).add(cur.max_child);
            if !u_need.is_finite() {
                return NatInf::Inf;
            }
            memo.update(cur.node_idx, |m| *m = u_need);
            color.update(cur.node_idx, |c| *c = 2u8);
            let _ = stack.pop();
            if stack.len() == 0usize {
                return u_need;
            }
            let parent_pos = stack.len() - 1usize;
            stack.update(parent_pos, |fr| fr.max_child = fr.max_child.max(u_need));
        }
    }

    NatInf::Inf
}

/// Applies one range-checked static relocation patch directly into `seg_bytes` at `off`, matching
/// `tcb::spec::obj::reloc::check_reloc_patch32` and `write_u64_le` (never masking out-of-range
/// branch or page displacements).
pub fn apply_relocation_patch(
    kind: RelocKind,
    sym: SymId,
    seg_bytes: &mut Vec<u8>,
    off: u64,
    site_vaddr: u64,
    target_vaddr: u64,
    addend: i64,
) -> (r: Result<(), LinkErr>)
    ensures seg_bytes.len() == old(seg_bytes).len()
{
    let target = match add_u64_i64_checked(target_vaddr, addend) {
        Option::Some(v) => v,
        Option::None => {
            return Result::Err(LinkErr::RelocOutOfRange {
                sym,
                site_vaddr,
                target_vaddr,
                kind,
            });
        }
    };

    let buf_len_u64 = seg_bytes.len() as u64;
    if kind == RelocKind::Abs64 {
        if off > buf_len_u64 || (buf_len_u64 - off) < 8u64 {
            return Result::Err(LinkErr::RelocOutOfRange {
                sym,
                site_vaddr,
                target_vaddr,
                kind,
            });
        }
        let at = usize::narrow(off);
        for b in 0u32..8u32 {
            let byte = u8::truncate(target >> (b * 8u32));
            seg_bytes.update(at + (b as usize), |slot| *slot = byte);
        }
        return Result::Ok(());
    }

    if off > buf_len_u64 || (buf_len_u64 - off) < 4u64 {
        return Result::Err(LinkErr::RelocOutOfRange {
            sym,
            site_vaddr,
            target_vaddr,
            kind,
        });
    }
    let at = usize::narrow(off);
    let orig_word: u32 = (seg_bytes[at] as u32)
        | ((seg_bytes[at + 1usize] as u32) << 8u32)
        | ((seg_bytes[at + 2usize] as u32) << 16u32)
        | ((seg_bytes[at + 3usize] as u32) << 24u32);

    let patched: u32 = match kind {
        RelocKind::A64Call26 => {
            let d = match signed_diff_u64(target, site_vaddr) {
                Option::Some(v) => v,
                Option::None => {
                    return Result::Err(LinkErr::RelocOutOfRange {
                        sym,
                        site_vaddr,
                        target_vaddr,
                        kind,
                    });
                }
            };
            if (d & 3i64) != 0i64 || d < -134_217_728i64 || d >= 134_217_728i64 {
                return Result::Err(LinkErr::RelocOutOfRange {
                    sym,
                    site_vaddr,
                    target_vaddr,
                    kind,
                });
            }
            let imm26 = u32::truncate((d / 4i64).cast_unsigned()) & 0x03ff_ffffu32;
            (orig_word & 0xfc00_0000u32) | imm26
        }
        RelocKind::A64AdrpHi21 => {
            let target_page = target >> 12u32;
            let site_page = site_vaddr >> 12u32;
            let pd = match signed_diff_u64(target_page, site_page) {
                Option::Some(v) => v,
                Option::None => {
                    return Result::Err(LinkErr::RelocOutOfRange {
                        sym,
                        site_vaddr,
                        target_vaddr,
                        kind,
                    });
                }
            };
            if pd < -1_048_576i64 || pd >= 1_048_576i64 {
                return Result::Err(LinkErr::RelocOutOfRange {
                    sym,
                    site_vaddr,
                    target_vaddr,
                    kind,
                });
            }
            let raw21 = u32::truncate(pd.cast_unsigned()) & 0x001f_ffffu32;
            let immlo = raw21 & 0x3u32;
            let immhi = (raw21 >> 2u32) & 0x7_ffffu32;
            (orig_word & 0x9f00_001fu32) | (immlo << 29u32) | (immhi << 5u32)
        }
        RelocKind::A64AddLo12 => {
            let lo12 = u32::truncate(target & 0xfffu64);
            (orig_word & 0xffc0_03ffu32) | (lo12 << 10u32)
        }
        RelocKind::A64LdrLo12(scale) => {
            if scale > 3u8 {
                return Result::Err(LinkErr::RelocOutOfRange {
                    sym,
                    site_vaddr,
                    target_vaddr,
                    kind,
                });
            }
            let gran: u64 = 1u64 << (scale as u32);
            let poff: u64 = target & 0xfffu64;
            if (poff % gran) != 0u64 {
                return Result::Err(LinkErr::RelocOutOfRange {
                    sym,
                    site_vaddr,
                    target_vaddr,
                    kind,
                });
            }
            let imm12 = u32::truncate(poff / gran) & 0xfffu32;
            (orig_word & 0xffc0_03ffu32) | (imm12 << 10u32)
        }
        RelocKind::X64Pc32 | RelocKind::X64Plt32 => {
            let d = match signed_diff_u64(target, site_vaddr) {
                Option::Some(v) => v,
                Option::None => {
                    return Result::Err(LinkErr::RelocOutOfRange {
                        sym,
                        site_vaddr,
                        target_vaddr,
                        kind,
                    });
                }
            };
            if d < -2_147_483_648i64 || d > 2_147_483_647i64 {
                return Result::Err(LinkErr::RelocOutOfRange {
                    sym,
                    site_vaddr,
                    target_vaddr,
                    kind,
                });
            }
            u32::truncate(d.cast_unsigned())
        }
        RelocKind::Abs64 => {
            return Result::Err(LinkErr::RelocOutOfRange {
                sym,
                site_vaddr,
                target_vaddr,
                kind,
            });
        }
    };

    seg_bytes.update(at, |b| *b = u8::truncate(patched));
    seg_bytes.update(at + 1usize, |b| *b = u8::truncate(patched >> 8u32));
    seg_bytes.update(at + 2usize, |b| *b = u8::truncate(patched >> 16u32));
    seg_bytes.update(at + 3usize, |b| *b = u8::truncate(patched >> 24u32));
    Result::Ok(())
}

/// Merges multiple per-crate relocatable objects (`RelocObject`) into a single combined
/// relocatable object for incremental builds or library archive construction, checking `FunId`
/// collision-freedom and global symbol uniqueness.
pub fn link_relocatable(
    cfg: &LinkConfig,
    objects: &[RelocObject],
) -> (r: Result<RelocObject, LinkErr>) with Alloc
    requires objects.len() > 0usize
    ensures match r {
        Result::Ok(obj) => obj.arch == cfg.arch && obj.os == cfg.os,
        Result::Err(_) => true,
    }
{
    if objects.len() == 0usize {
        return Result::Err(LinkErr::EmptyInput);
    }
    for oi in 0usize..objects.len() {
        if objects[oi].arch != cfg.arch {
            return Result::Err(LinkErr::ArchMismatch);
        }
        if objects[oi].os != cfg.os {
            return Result::Err(LinkErr::OsMismatch);
        }
    }
    let _ = check_fun_id_collision_free(objects)?;

    // Merge sections into up to 4 buckets: 0 = Text, 1 = Rodata, 2 = Data, 3 = Bss.
    let mut bucket_bytes: Vec<Vec<u8>> = Vec::with_capacity(4usize);
    let mut bucket_memsz: Vec<u64> = Vec::filled(4usize, 0u64);
    let mut bucket_align: Vec<u64> = Vec::filled(4usize, 1u64);
    let mut bucket_used: Vec<bool> = Vec::filled(4usize, false);
    for _ in 0usize..4usize {
        bucket_bytes.push(Vec::new());
    }

    // Track per-(obj_idx, sec_idx) -> Option<(bucket_idx, base_offset)>.
    let mut sec_map: Vec<Vec<Option<(usize, u64)>>> = Vec::with_capacity(objects.len());
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        let mut obj_sec_map: Vec<Option<(usize, u64)>> = Vec::with_capacity(obj.sections.len());
        for si in 0usize..obj.sections.len() {
            let s = &obj.sections[si];
            if !is_pow2_u64(s.align) {
                return Result::Err(LinkErr::ObjectWrite(ObjErr::InvalidAlignment(s.align)));
            }
            let b_opt: Option<usize> = match s.kind {
                ObjSectionKind::Text => Option::Some(0usize),
                ObjSectionKind::Rodata => Option::Some(1usize),
                ObjSectionKind::Data => Option::Some(2usize),
                ObjSectionKind::Bss => Option::Some(3usize),
                ObjSectionKind::DebugSiteMap => Option::None,
            };
            match b_opt {
                Option::None => obj_sec_map.push(Option::None),
                Option::Some(b) => {
                    bucket_used.update(b, |u| *u = true);
                    if s.align > bucket_align[b] {
                        bucket_align.update(b, |a| *a = s.align);
                    }
                    let base_off: u64 = if b == 3usize {
                        let aligned = align_up_u64(bucket_memsz[b], s.align)?;
                        let next_sz = match aligned.checked_add(s.mem_size) {
                            Option::Some(v) => v,
                            Option::None => return Result::Err(LinkErr::AddressOverflow),
                        };
                        bucket_memsz.update(b, |m| *m = next_sz);
                        aligned
                    } else {
                        let aligned = bucket_bytes.update(b, |buf| {
                            pad_section_bytes(buf, s.align, b == 0usize, cfg.arch)
                        })?;
                        bucket_bytes.update(b, |buf| {
                            buf.extend_from_slice(s.bytes.as_slice());
                        });
                        let new_len = bucket_bytes[b].len() as u64;
                        bucket_memsz.update(b, |m| *m = new_len);
                        aligned
                    };
                    obj_sec_map.push(Option::Some((b, base_off)));
                }
            }
        }
        sec_map.push(obj_sec_map);
    }

    // Build final `sections` list and map `bucket_idx -> final_sec_idx`.
    let mut sections: Vec<ObjSection> = Vec::new();
    let mut bucket_to_sec: Vec<Option<u32>> = Vec::filled(4usize, Option::None);
    for b in 0usize..4usize {
        if !bucket_used[b] {
            continue;
        }
        let sec_idx = u32::narrow(sections.len());
        bucket_to_sec.update(b, |slot| *slot = Option::Some(sec_idx));
        let (sec_name, sec_kind): (&'static str, ObjSectionKind) = match (cfg.os, b) {
            (ObjOs::Linux, 0usize) => (".text", ObjSectionKind::Text),
            (ObjOs::Linux, 1usize) => (".rodata", ObjSectionKind::Rodata),
            (ObjOs::Linux, 2usize) => (".data", ObjSectionKind::Data),
            (ObjOs::Linux, _) => (".bss", ObjSectionKind::Bss),
            (ObjOs::MacOs, 0usize) => ("__text", ObjSectionKind::Text),
            (ObjOs::MacOs, 1usize) => ("__const", ObjSectionKind::Rodata),
            (ObjOs::MacOs, 2usize) => ("__data", ObjSectionKind::Data),
            (ObjOs::MacOs, _) => ("__bss", ObjSectionKind::Bss),
        };
        sections.push(ObjSection {
            name: String::from_str(sec_name),
            kind: sec_kind,
            align: bucket_align[b],
            bytes: bucket_bytes[b].clone(),
            mem_size: bucket_memsz[b],
        });
    }
    if sections.len() == 0usize {
        return Result::Err(LinkErr::EmptyInput);
    }

    // Merge symbols: pass 1 registers all defined globals & locals; pass 2 resolves/adds undefs.
    let mut merged_syms: Vec<ObjSymbol> = Vec::new();
    let mut sym_remap: Vec<Vec<(SymId, SymId)>> = Vec::with_capacity(objects.len());
    for oi in 0usize..objects.len() {
        sym_remap.push(Vec::with_capacity(objects[oi].symbols.len()));
    }

    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for si in 0usize..obj.symbols.len() {
            let sym = &obj.symbols[si];
            if !sym.defined {
                continue;
            }
            if sym.bind == ObjSymBind::Global {
                for mi in 0usize..merged_syms.len() {
                    if merged_syms[mi].defined
                        && merged_syms[mi].bind == ObjSymBind::Global
                        && merged_syms[mi].name == sym.name
                    {
                        return Result::Err(LinkErr::DuplicateSymbol {
                            name: sym.name.clone(),
                        });
                    }
                }
            }
            let (new_sec, new_off): (Option<u32>, u64) = match sym.section {
                Option::Some(old_sec) => {
                    let old_si = old_sec as usize;
                    if old_si >= sec_map[oi].len() {
                        return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds));
                    }
                    match sec_map[oi][old_si] {
                        Option::Some((b, base_off)) => {
                            let final_sec = match bucket_to_sec[b] {
                                Option::Some(fs) => fs,
                                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds)),
                            };
                            let off = match base_off.checked_add(sym.offset) {
                                Option::Some(v) => v,
                                Option::None => return Result::Err(LinkErr::AddressOverflow),
                            };
                            (Option::Some(final_sec), off)
                        }
                        Option::None => (Option::None, sym.offset),
                    }
                }
                Option::None => (Option::None, sym.offset),
            };
            if merged_syms.len() > (u32::MAX as usize) {
                return Result::Err(LinkErr::AddressOverflow);
            }
            let new_id: SymId = SymId(u32::narrow(merged_syms.len()));
            merged_syms.push(ObjSymbol {
                id: new_id,
                name: sym.name.clone(),
                section: new_sec,
                offset: new_off,
                size: sym.size,
                bind: sym.bind,
                kind: sym.kind,
                defined: true,
                fun_id: sym.fun_id,
                ext_id: sym.ext_id,
            });
            sym_remap.update(oi, |m| m.push((sym.id, new_id)));
        }
    }

    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for si in 0usize..obj.symbols.len() {
            let sym = &obj.symbols[si];
            if sym.defined {
                continue;
            }
            // Resolve against an already-registered global symbol (defined or undefined) by name or FunId/ExternId.
            let mut resolved: Option<SymId> = Option::None;
            for mi in 0usize..merged_syms.len() {
                let cand = &merged_syms[mi];
                let match_by_id = (sym.fun_id.is_some() && cand.fun_id == sym.fun_id)
                    || (sym.ext_id.is_some() && cand.ext_id == sym.ext_id);
                if cand.bind == ObjSymBind::Global && (cand.name == sym.name || match_by_id) {
                    resolved = Option::Some(cand.id);
                    break;
                }
            }
            let new_id = match resolved {
                Option::Some(id) => id,
                Option::None => {
                    if merged_syms.len() > (u32::MAX as usize) {
                        return Result::Err(LinkErr::AddressOverflow);
                    }
                    let nid = SymId(u32::narrow(merged_syms.len()));
                    merged_syms.push(ObjSymbol {
                        id: nid,
                        name: sym.name.clone(),
                        section: Option::None,
                        offset: 0u64,
                        size: 0u64,
                        bind: sym.bind,
                        kind: sym.kind,
                        defined: false,
                        fun_id: sym.fun_id,
                        ext_id: sym.ext_id,
                    });
                    nid
                }
            };
            sym_remap.update(oi, |m| m.push((sym.id, new_id)));
        }
    }

    // Remap relocations into merged section indices and symbol IDs.
    let mut merged_relocs: Vec<ObjRelocEntry> = Vec::new();
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for ri in 0usize..obj.relocs.len() {
            let rel = obj.relocs[ri];
            let old_si = rel.section as usize;
            if old_si >= sec_map[oi].len() {
                return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds));
            }
            let (b, base_off) = match sec_map[oi][old_si] {
                Option::Some(pair) => pair,
                Option::None => continue,
            };
            let final_sec = match bucket_to_sec[b] {
                Option::Some(fs) => fs,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds)),
            };
            let new_off = match base_off.checked_add(rel.offset) {
                Option::Some(v) => v,
                Option::None => return Result::Err(LinkErr::AddressOverflow),
            };
            let mut mapped_sym: Option<SymId> = Option::None;
            for k in 0usize..sym_remap[oi].len() {
                if sym_remap[oi][k].0 == rel.sym {
                    mapped_sym = Option::Some(sym_remap[oi][k].1);
                    break;
                }
            }
            let new_sym = match mapped_sym {
                Option::Some(id) => id,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::MissingSymbol(rel.sym))),
            };
            merged_relocs.push(ObjRelocEntry {
                section: final_sec,
                offset: new_off,
                sym: new_sym,
                kind: rel.kind,
                addend: rel.addend,
            });
        }
    }

    // Collect debug sites and optional presentation-only debug section.
    let mut debug_sites: Vec<DebugSiteSpan> = Vec::new();
    if cfg.emit_debug_sites {
        for oi in 0usize..objects.len() {
            debug_sites.extend_from_slice(objects[oi].debug_sites.as_slice());
        }
        if debug_sites.len() > 0usize {
            let dbg_bytes = encode_debug_sites_local(debug_sites.as_slice());
            let dbg_len = dbg_bytes.len() as u64;
            let dbg_name = match cfg.os {
                ObjOs::Linux => String::from_str(ELF_DEBUG_SITES_SECTION),
                ObjOs::MacOs => String::from_str("__sites"),
            };
            sections.push(ObjSection {
                name: dbg_name,
                kind: ObjSectionKind::DebugSiteMap,
                align: 8u64,
                bytes: dbg_bytes,
                mem_size: dbg_len,
            });
        }
    }

    let mut out = RelocObject {
        arch: cfg.arch,
        os: cfg.os,
        sections,
        symbols: merged_syms,
        relocs: merged_relocs,
        debug_sites,
        content_hash: ObjHash::ZERO,
    };
    let serialized = match cfg.os {
        ObjOs::Linux => match write_elf64_reloc(&out) {
            Result::Ok(bs) => bs,
            Result::Err(e) => return Result::Err(LinkErr::ObjectWrite(e)),
        },
        ObjOs::MacOs => match write_macho64_object(&out) {
            Result::Ok(bs) => bs,
            Result::Err(e) => return Result::Err(LinkErr::ObjectWrite(e)),
        },
    };
    out.content_hash = ObjHash::from_digest(blake3::hash(serialized.as_slice()));
    Result::Ok(out)
}

/// Links one or more relocatable objects into a final static Linux `ET_EXEC` or macOS `MH_EXECUTE`
/// executable.
///
/// Checks `FunId` collision-freedom, lays out page-aligned non-overlapping `RX`/`R`/`RW` segments,
/// patches all static relocations (or builds `LC_DYLD_CHAINED_FIXUPS` on macOS), computes
/// `stack_need` against `frames`, serializes `exe_bytes` via `write_elf64_exec` /
/// `write_macho64_exec`, and records `ImageHash = blake3::hash(&exe_bytes)`.
pub fn link_executable(
    cfg: &LinkConfig,
    objects: &[RelocObject],
    consts: &[LinkedConst],
    frames: FrameTableX,
    trap_sites: Vec<ImageTrapSiteX>,
) -> (r: Result<LinkedOutput, LinkErr>) with Alloc
    requires objects.len() > 0usize
    ensures match r {
        Result::Ok(out) => out.arch == cfg.arch
            && out.os == cfg.os
            && out.requested_stack == cfg.requested_stack_bytes
            && out.image_hash == ImageHash::from_digest(blake3::hash(out.exe_bytes.as_slice()))
            && linked_output_valid(&out),
        Result::Err(_) => true,
    }
{
    if objects.len() == 0usize {
        return Result::Err(LinkErr::EmptyInput);
    }
    if cfg.requested_stack_bytes == 0u64 || cfg.requested_stack_bytes > MAX_REQUESTED_STACK_BYTES {
        return Result::Err(LinkErr::InvalidStackSize(cfg.requested_stack_bytes));
    }
    let pg = target_page_size(cfg.arch, cfg.os);
    if (cfg.base_vaddr % pg) != 0u64 || cfg.base_vaddr >= EXT_STUB_BASE {
        return Result::Err(LinkErr::AddressOverflow);
    }
    for oi in 0usize..objects.len() {
        if objects[oi].arch != cfg.arch {
            return Result::Err(LinkErr::ArchMismatch);
        }
        if objects[oi].os != cfg.os {
            return Result::Err(LinkErr::OsMismatch);
        }
    }

    // 1. Check 64-bit `FunId` collision-freedom across all input objects.
    let _ = check_fun_id_collision_free(objects)?;

    // 2. Merge loadable sections into up to 3 W^X segment buckets:
    //    bucket 0 = RX (code), bucket 1 = R (.rodata), bucket 2 = RW (.data + .bss).
    let mut bucket_bytes: Vec<Vec<u8>> = Vec::with_capacity(3usize);
    let mut bucket_bss_extra: Vec<u64> = Vec::filled(3usize, 0u64);
    let mut bucket_used: Vec<bool> = Vec::filled(3usize, false);
    for _ in 0usize..3usize {
        bucket_bytes.push(Vec::new());
    }
    // On macOS, reserve `[0..MACOS_TEXT_HDR_RESERVE)` at offset 0 of `__TEXT` for Mach-O headers.
    if cfg.os == ObjOs::MacOs {
        bucket_bytes.update(0usize, |buf| {
            for _ in 0usize..usize::narrow(MACOS_TEXT_HDR_RESERVE) {
                buf.push(0u8);
            }
        });
    }

    // Track per-(obj_idx, sec_idx) -> Option<(bucket_idx, base_off_in_bucket)>.
    let mut sec_place: Vec<Vec<Option<(usize, u64)>>> = Vec::with_capacity(objects.len());
    // Pass 2a: place initialized sections (Text, Rodata, Data) first so Bss appends strictly at end of RW.
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        let mut o_map: Vec<Option<(usize, u64)>> = Vec::filled(obj.sections.len(), Option::None);
        for si in 0usize..obj.sections.len() {
            let s = &obj.sections[si];
            if !is_pow2_u64(s.align) {
                return Result::Err(LinkErr::ObjectWrite(ObjErr::InvalidAlignment(s.align)));
            }
            if s.kind == ObjSectionKind::Bss || s.kind == ObjSectionKind::DebugSiteMap {
                continue;
            }
            let b = match loadable_bucket(s.kind) {
                Option::Some(idx) => idx,
                Option::None => continue,
            };
            bucket_used.update(b, |u| *u = true);
            let base_off = bucket_bytes.update(b, |buf| {
                pad_section_bytes(buf, s.align, b == 0usize, cfg.arch)
            })?;
            bucket_bytes.update(b, |buf| {
                buf.extend_from_slice(s.bytes.as_slice());
            });
            o_map.update(si, |slot| *slot = Option::Some((b, base_off)));
        }
        sec_place.push(o_map);
    }
    // Pass 2b: place zero-initialized Bss sections after initialized Data in bucket 2 (RW).
    let mut rw_bss_cursor: u64 = bucket_bytes[2usize].len() as u64;
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for si in 0usize..obj.sections.len() {
            let s = &obj.sections[si];
            if s.kind != ObjSectionKind::Bss {
                continue;
            }
            bucket_used.update(2usize, |u| *u = true);
            let base_off = align_up_u64(rw_bss_cursor, s.align)?;
            rw_bss_cursor = match base_off.checked_add(s.mem_size) {
                Option::Some(v) => v,
                Option::None => return Result::Err(LinkErr::AddressOverflow),
            };
            let data_len = bucket_bytes[2usize].len() as u64;
            bucket_bss_extra.update(2usize, |ex| *ex = rw_bss_cursor - data_len);
            sec_place.update(oi, |o_map| {
                o_map.update(si, |slot| *slot = Option::Some((2usize, base_off)));
            });
        }
    }

    // 3. Assign strictly increasing, page-aligned, disjoint virtual addresses and file offsets.
    let mut segments: Vec<LinkedSegment> = Vec::new();
    let mut bucket_to_seg: Vec<Option<u32>> = Vec::filled(3usize, Option::None);
    let mut active_buckets: usize = 0usize;
    for b in 0usize..3usize {
        if bucket_used[b] {
            active_buckets += 1usize;
        }
    }
    if active_buckets == 0usize {
        return Result::Err(LinkErr::EmptyInput);
    }

    let mut next_vaddr: u64 = cfg.base_vaddr;
    let mut next_linux_foff: u64 = align_up_u64(
        64u64 + (((active_buckets as u64) + 1u64) * 56u64),
        LINUX_PAGE_SIZE,
    )?;

    for b in 0usize..3usize {
        if !bucket_used[b] {
            continue;
        }
        let seg_idx = u32::narrow(segments.len());
        bucket_to_seg.update(b, |slot| *slot = Option::Some(seg_idx));
        let fsz = bucket_bytes[b].len() as u64;
        let raw_msz = match fsz.checked_add(bucket_bss_extra[b]) {
            Option::Some(v) => v,
            Option::None => return Result::Err(LinkErr::AddressOverflow),
        };
        let min_msz = if raw_msz == 0u64 { 1u64 } else { raw_msz };
        let msz = match cfg.os {
            ObjOs::MacOs => align_up_u64(min_msz, pg)?,
            ObjOs::Linux => min_msz,
        };
        let vaddr = next_vaddr;
        let seg_end = match vaddr.checked_add(msz) {
            Option::Some(v) => v,
            Option::None => return Result::Err(LinkErr::AddressOverflow),
        };
        if seg_end > EXT_STUB_BASE {
            return Result::Err(LinkErr::AddressOverflow);
        }
        next_vaddr = align_up_u64(seg_end, pg)?;

        let file_off: u64 = match cfg.os {
            ObjOs::MacOs => vaddr - cfg.base_vaddr,
            ObjOs::Linux => {
                let fo = next_linux_foff;
                let fo_end = match fo.checked_add(fsz) {
                    Option::Some(v) => v,
                    Option::None => return Result::Err(LinkErr::AddressOverflow),
                };
                next_linux_foff = align_up_u64(fo_end, LINUX_PAGE_SIZE)?;
                fo
            }
        };

        let (seg_name, perm): (&'static str, SegPerm) = match (cfg.os, b) {
            (ObjOs::Linux, 0usize) => (".text", SegPerm::RX),
            (ObjOs::Linux, 1usize) => (".rodata", SegPerm::R),
            (ObjOs::Linux, _) => (".data", SegPerm::RW),
            (ObjOs::MacOs, 0usize) => ("__TEXT", SegPerm::RX),
            (ObjOs::MacOs, 1usize) => ("__RODATA", SegPerm::R),
            (ObjOs::MacOs, _) => ("__DATA", SegPerm::RW),
        };

        segments.push(LinkedSegment {
            name: String::from_str(seg_name),
            vaddr,
            file_off,
            file_size: fsz,
            mem_size: msz,
            align: pg,
            perm,
            bytes: bucket_bytes[b].clone(),
        });
    }

    // 4. Resolve all symbols across input objects and capture unpatched `LinkedPlacement` slices.
    let mut symbols: Vec<LinkedSymbol> = Vec::new();
    let mut sym_binds: Vec<ObjSymBind> = Vec::new();
    let mut sym_kinds: Vec<ObjSymKind> = Vec::new();
    let mut sym_remap: Vec<Vec<(SymId, usize)>> = Vec::with_capacity(objects.len());
    for oi in 0usize..objects.len() {
        sym_remap.push(Vec::with_capacity(objects[oi].symbols.len()));
    }
    let mut placements: Vec<LinkedPlacement> = Vec::new();

    // Pass 4a: register all defined symbols.
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for si in 0usize..obj.symbols.len() {
            let sym = &obj.symbols[si];
            if !sym.defined {
                continue;
            }
            if sym.bind == ObjSymBind::Global {
                for mi in 0usize..symbols.len() {
                    if symbols[mi].defined
                        && sym_binds[mi] == ObjSymBind::Global
                        && symbols[mi].name == sym.name
                    {
                        return Result::Err(LinkErr::DuplicateSymbol {
                            name: sym.name.clone(),
                        });
                    }
                }
            }
            let old_sec = match sym.section {
                Option::Some(s) => s as usize,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds)),
            };
            if old_sec >= sec_place[oi].len() {
                return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds));
            }
            let (b, base_off) = match sec_place[oi][old_sec] {
                Option::Some(p) => p,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds)),
            };
            let seg_idx = match bucket_to_seg[b] {
                Option::Some(idx) => idx,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds)),
            };
            let off = match base_off.checked_add(sym.offset) {
                Option::Some(v) => v,
                Option::None => return Result::Err(LinkErr::AddressOverflow),
            };
            let vaddr = match segments[seg_idx as usize].vaddr.checked_add(off) {
                Option::Some(v) => v,
                Option::None => return Result::Err(LinkErr::AddressOverflow),
            };
            if symbols.len() > (u32::MAX as usize) {
                return Result::Err(LinkErr::AddressOverflow);
            }
            let sym_pos = symbols.len();
            let sid: SymId = SymId(u32::narrow(sym_pos));
            let is_code = segments[seg_idx as usize].perm == SegPerm::RX;
            symbols.push(LinkedSymbol {
                id: sid,
                name: sym.name.clone(),
                seg_idx,
                off,
                vaddr,
                size: sym.size,
                defined: true,
                is_code,
                fun_id: sym.fun_id,
                ext_id: sym.ext_id,
            });
            sym_binds.push(sym.bind);
            sym_kinds.push(sym.kind);
            sym_remap.update(oi, |m| m.push((sym.id, sym_pos)));

            // Record certified function placement with exact unpatched object code slice.
            if is_code {
                match sym.fun_id {
                    Option::Some(fid) => {
                        let orig_sec = &obj.sections[old_sec];
                        let slice_lo = usize::narrow(sym.offset);
                        let slice_end_u64 = match sym.offset.checked_add(sym.size) {
                            Option::Some(v) => v,
                            Option::None => return Result::Err(LinkErr::AddressOverflow),
                        };
                        if slice_end_u64 > (orig_sec.bytes.len() as u64) {
                            return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds));
                        }
                        let slice_hi = usize::narrow(slice_end_u64);
                        let mut slice_bytes: Vec<u8> = Vec::with_capacity(slice_hi - slice_lo);
                        slice_bytes.extend_from_slice(&orig_sec.bytes[slice_lo..slice_hi]);
                        placements.push(LinkedPlacement {
                            fid,
                            sym_id: sid,
                            seg_idx,
                            code_off: off,
                            code_len: sym.size,
                            obj_slice_bytes: slice_bytes,
                        });
                    }
                    Option::None => {}
                }
            }
        }
    }

    // Sort `placements` strictly ascending by `fid.0` (collision-freedom already verified).
    for i in 1usize..placements.len() {
        let mut k = i;
        while k > 0usize && placements[k - 1usize].fid.0 > placements[k].fid.0
            decreases k
        {
            placements.swap(k - 1usize, k);
            k -= 1usize;
        }
    }

    // Pass 4b: resolve undefined symbols (Linux forbids ALL undefined symbols; macOS allows extern imports).
    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        for si in 0usize..obj.symbols.len() {
            let sym = &obj.symbols[si];
            if sym.defined {
                continue;
            }
            let mut found_pos: Option<usize> = Option::None;
            for mi in 0usize..symbols.len() {
                let cand = &symbols[mi];
                let id_match = (sym.fun_id.is_some() && cand.fun_id == sym.fun_id)
                    || (sym.ext_id.is_some() && cand.ext_id == sym.ext_id);
                if sym_binds[mi] == ObjSymBind::Global && (cand.name == sym.name || id_match) {
                    found_pos = Option::Some(mi);
                    break;
                }
            }
            let target_pos = match found_pos {
                Option::Some(pos) => pos,
                Option::None => {
                    if cfg.os == ObjOs::Linux {
                        if sym.ext_id.is_some() || sym.kind == ObjSymKind::Extern {
                            return Result::Err(LinkErr::DisallowedLinuxExtern {
                                name: sym.name.clone(),
                            });
                        }
                        return Result::Err(LinkErr::UndefinedSymbol {
                            name: sym.name.clone(),
                        });
                    }
                    if sym.ext_id.is_none() && sym.kind != ObjSymKind::Extern {
                        return Result::Err(LinkErr::UndefinedSymbol {
                            name: sym.name.clone(),
                        });
                    }
                    if symbols.len() > (u32::MAX as usize) {
                        return Result::Err(LinkErr::AddressOverflow);
                    }
                    let pos = symbols.len();
                    let sid = SymId(u32::narrow(pos));
                    symbols.push(LinkedSymbol {
                        id: sid,
                        name: sym.name.clone(),
                        seg_idx: 0u32,
                        off: 0u64,
                        vaddr: 0u64,
                        size: 0u64,
                        defined: false,
                        is_code: false,
                        fun_id: Option::None,
                        ext_id: sym.ext_id,
                    });
                    sym_binds.push(ObjSymBind::Global);
                    sym_kinds.push(ObjSymKind::Extern);
                    pos
                }
            };
            sym_remap.update(oi, |m| m.push((sym.id, target_pos)));
        }
    }

    // 5. Locate configured entry point inside an `RX` segment.
    let mut entry_opt: Option<(u32, u64, u64)> = Option::None;
    for mi in 0usize..symbols.len() {
        let s = &symbols[mi];
        if s.defined && s.name == cfg.entry_symbol {
            let seg = &segments[s.seg_idx as usize];
            if seg.perm == SegPerm::RX
                && s.off <= seg.mem_size
                && (seg.mem_size - s.off) >= 4u64
                && (cfg.arch != ObjArch::A64 || (s.vaddr & 3u64) == 0u64)
            {
                entry_opt = Option::Some((s.seg_idx, s.off, s.vaddr));
                break;
            }
        }
    }
    let (entry_seg, entry_off, entry_vaddr) = match entry_opt {
        Option::Some(e) => e,
        Option::None => {
            return Result::Err(LinkErr::MissingEntryPoint {
                name: cfg.entry_symbol.clone(),
            });
        }
    };

    // 6. Patch static relocations, pair A64 `adrp`+`add`/`ldr`, and build macOS chained fixups.
    let mut linked_relocs: Vec<LinkedReloc> = Vec::new();
    let mut linked_fixups: Vec<LinkedFixup> = Vec::new();

    for oi in 0usize..objects.len() {
        let obj = &objects[oi];
        let mut consumed_lo12: Vec<bool> = Vec::filled(obj.relocs.len(), false);

        for ri in 0usize..obj.relocs.len() {
            let rel = obj.relocs[ri];
            let old_si = rel.section as usize;
            if old_si >= sec_place[oi].len() {
                return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds));
            }
            let (b, base_off) = match sec_place[oi][old_si] {
                Option::Some(pair) => pair,
                Option::None => continue,
            };
            let seg_idx = match bucket_to_seg[b] {
                Option::Some(idx) => idx,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::SectionBounds)),
            };
            let patch_off = match base_off.checked_add(rel.offset) {
                Option::Some(v) => v,
                Option::None => return Result::Err(LinkErr::AddressOverflow),
            };
            let site_vaddr = match segments[seg_idx as usize].vaddr.checked_add(patch_off) {
                Option::Some(v) => v,
                Option::None => return Result::Err(LinkErr::AddressOverflow),
            };

            let mut target_pos_opt: Option<usize> = Option::None;
            for k in 0usize..sym_remap[oi].len() {
                if sym_remap[oi][k].0 == rel.sym {
                    target_pos_opt = Option::Some(sym_remap[oi][k].1);
                    break;
                }
            }
            let target_pos = match target_pos_opt {
                Option::Some(p) => p,
                Option::None => return Result::Err(LinkErr::ObjectWrite(ObjErr::MissingSymbol(rel.sym))),
            };
            let target_sym = &symbols[target_pos];

            let mut fixup_idx: Option<u32> = Option::None;
            if rel.kind == RelocKind::Abs64 && cfg.os == ObjOs::MacOs {
                let seg_perm = segments[seg_idx as usize].perm;
                let seg_msz = segments[seg_idx as usize].mem_size;
                if seg_perm != SegPerm::RW
                    || (patch_off & 3u64) != 0u64
                    || patch_off > seg_msz
                    || (seg_msz - patch_off) < 8u64
                {
                    return Result::Err(LinkErr::RelocOutOfRange {
                        sym: target_sym.id,
                        site_vaddr,
                        target_vaddr: target_sym.vaddr,
                        kind: rel.kind,
                    });
                }
                if linked_fixups.len() > (u32::MAX as usize) {
                    return Result::Err(LinkErr::AddressOverflow);
                }
                let fx_i = u32::narrow(linked_fixups.len());
                if target_sym.defined {
                    let target_va = match add_u64_i64_checked(target_sym.vaddr, rel.addend) {
                        Option::Some(v) => v,
                        Option::None => {
                            return Result::Err(LinkErr::RelocOutOfRange {
                                sym: target_sym.id,
                                site_vaddr,
                                target_vaddr: target_sym.vaddr,
                                kind: rel.kind,
                            });
                        }
                    };
                    segments.update(seg_idx as usize, |seg| {
                        apply_relocation_patch(
                            rel.kind,
                            target_sym.id,
                            &mut seg.bytes,
                            patch_off,
                            site_vaddr,
                            target_sym.vaddr,
                            rel.addend,
                        )
                    })?;
                    linked_fixups.push(LinkedFixup::Rebase64 {
                        seg_idx,
                        off: patch_off,
                        vaddr: site_vaddr,
                        target_vaddr: target_va,
                    });
                } else {
                    let ext = match target_sym.ext_id {
                        Option::Some(eid) => eid,
                        Option::None => ExternId::from_raw(target_sym.id.0 as u64),
                    };
                    linked_fixups.push(LinkedFixup::Bind64 {
                        seg_idx,
                        off: patch_off,
                        vaddr: site_vaddr,
                        sym: target_sym.id,
                        ext,
                    });
                }
                fixup_idx = Option::Some(fx_i);
            } else {
                if !target_sym.defined {
                    return Result::Err(LinkErr::UndefinedSymbol {
                        name: target_sym.name.clone(),
                    });
                }
                segments.update(seg_idx as usize, |seg| {
                    apply_relocation_patch(
                        rel.kind,
                        target_sym.id,
                        &mut seg.bytes,
                        patch_off,
                        site_vaddr,
                        target_sym.vaddr,
                        rel.addend,
                    )
                })?;
            }

            // Record witness `LinkedReloc` entry (pairing A64 `adrp` with its matching `add`/`ldr`).
            if consumed_lo12[ri] {
                continue;
            }
            let addend_u64 = rel.addend.cast_unsigned();
            if rel.kind == RelocKind::A64AdrpHi21 {
                let mut pair_kind = RelocKind::A64AdrpHi21;
                let mut pair_delta: u32 = 4u32;
                for rj in (ri + 1usize)..obj.relocs.len() {
                    if consumed_lo12[rj] {
                        continue;
                    }
                    let lo_rel = obj.relocs[rj];
                    if lo_rel.section == rel.section
                        && lo_rel.sym == rel.sym
                        && lo_rel.addend == rel.addend
                        && lo_rel.offset > rel.offset
                    {
                        let delta_u64 = lo_rel.offset - rel.offset;
                        if delta_u64 <= (u32::MAX as u64) {
                            match lo_rel.kind {
                                RelocKind::A64AddLo12 => {
                                    pair_kind = RelocKind::A64AdrpHi21;
                                    pair_delta = u32::narrow(delta_u64);
                                    consumed_lo12.update(rj, |c| *c = true);
                                    break;
                                }
                                RelocKind::A64LdrLo12(sc) => {
                                    pair_kind = RelocKind::A64LdrLo12(sc);
                                    pair_delta = u32::narrow(delta_u64);
                                    consumed_lo12.update(rj, |c| *c = true);
                                    break;
                                }
                                _ => {}
                            }
                        }
                    }
                }
                linked_relocs.push(LinkedReloc {
                    seg_idx,
                    off: patch_off,
                    kind: pair_kind,
                    pair_delta_bytes: pair_delta,
                    target: target_sym.id,
                    addend: addend_u64,
                    fixup_idx,
                });
            } else {
                linked_relocs.push(LinkedReloc {
                    seg_idx,
                    off: patch_off,
                    kind: rel.kind,
                    pair_delta_bytes: 0u32,
                    target: target_sym.id,
                    addend: addend_u64,
                    fixup_idx,
                });
            }
        }
    }

    // 7. Collect presentation-only debug sites (excluded from `Image`).
    let mut debug_sites: Vec<DebugSiteSpan> = Vec::new();
    if cfg.emit_debug_sites {
        for oi in 0usize..objects.len() {
            debug_sites.extend_from_slice(objects[oi].debug_sites.as_slice());
        }
    }

    // 8. Compute certified `stack_need` over `frames`.
    let stack_need = compute_stack_need(&frames, frames.entry_sym);

    // 9. Build container `ObjSymbol` list and serialize final ELF64 `ET_EXEC` or Mach-O `MH_EXECUTE`.
    let mut container_syms: Vec<ObjSymbol> = Vec::with_capacity(symbols.len());
    for i in 0usize..symbols.len() {
        let s = &symbols[i];
        container_syms.push(ObjSymbol {
            id: s.id,
            name: s.name.clone(),
            section: if s.defined { Option::Some(s.seg_idx) } else { Option::None },
            offset: if s.defined { s.off } else { 0u64 },
            size: s.size,
            bind: sym_binds[i],
            kind: sym_kinds[i],
            defined: s.defined,
            fun_id: s.fun_id,
            ext_id: s.ext_id,
        });
    }

    let exe_bytes: Vec<u8> = match cfg.os {
        ObjOs::Linux => {
            let mut elf_segs: Vec<ElfExecSegment> = Vec::with_capacity(segments.len());
            for i in 0usize..segments.len() {
                let s = &segments[i];
                elf_segs.push(ElfExecSegment {
                    vaddr: s.vaddr,
                    file_off: s.file_off,
                    file_size: s.file_size,
                    mem_size: s.mem_size,
                    align: s.align,
                    perm: s.perm,
                    bytes: s.bytes.clone(),
                });
            }
            let elf_layout = ElfExecLayout {
                arch: cfg.arch,
                entry_vaddr,
                stack_bytes: cfg.requested_stack_bytes,
                segments: elf_segs,
                symbols: container_syms,
                debug_sites: debug_sites.clone(),
            };
            match write_elf64_exec(&elf_layout) {
                Result::Ok(bs) => bs,
                Result::Err(e) => return Result::Err(LinkErr::ObjectWrite(e)),
            }
        }
        ObjOs::MacOs => {
            let mut macho_segs: Vec<MachoSegmentSpec> = Vec::with_capacity(segments.len());
            for i in 0usize..segments.len() {
                let s = &segments[i];
                macho_segs.push(MachoSegmentSpec {
                    name: s.name.clone(),
                    vaddr: s.vaddr,
                    file_off: s.file_off,
                    file_size: s.file_size,
                    vm_size: s.mem_size,
                    perm: s.perm,
                    bytes: s.bytes.clone(),
                });
            }
            let mut macho_fixups: Vec<MachoFixupSite> = Vec::with_capacity(linked_fixups.len());
            for i in 0usize..linked_fixups.len() {
                match linked_fixups[i] {
                    LinkedFixup::Rebase64 { seg_idx, off, vaddr, target_vaddr } => {
                        macho_fixups.push(MachoFixupSite {
                            seg_idx,
                            seg_off: off,
                            vaddr,
                            kind: MachoFixupKind::Rebase64 {
                                target_vaddr,
                                high8: 0u8,
                            },
                        });
                    }
                    LinkedFixup::Bind64 { seg_idx, off, vaddr, sym, ext: _ } => {
                        macho_fixups.push(MachoFixupSite {
                            seg_idx,
                            seg_off: off,
                            vaddr,
                            kind: MachoFixupKind::Bind64 { sym, addend: 0i8 },
                        });
                    }
                }
            }
            let entry_off_from_text = entry_vaddr - cfg.base_vaddr;
            let macho_layout = MachoExecLayout {
                arch: cfg.arch,
                text_vmaddr: cfg.base_vaddr,
                entry_off: entry_off_from_text,
                stack_bytes: cfg.requested_stack_bytes,
                segments: macho_segs,
                symbols: container_syms,
                fixups: macho_fixups,
                debug_sites: debug_sites.clone(),
            };
            let bs = match write_macho64_exec(&macho_layout) {
                Result::Ok(b) => b,
                Result::Err(e) => return Result::Err(LinkErr::ObjectWrite(e)),
            };
            // Sync finalized segment bytes (Mach-O header in `__TEXT` and chained fixup words in
            // `__DATA`) back into `segments` so `LinkedOutput` matches `parse_macho64(exe_bytes)`.
            for i in 0usize..segments.len() {
                let fo = usize::narrow(segments[i].file_off);
                let fsz = usize::narrow(segments[i].file_size);
                if fo <= bs.len() && fsz <= (bs.len() - fo) {
                    let mut synced: Vec<u8> = Vec::with_capacity(fsz);
                    synced.extend_from_slice(&bs[fo..(fo + fsz)]);
                    segments.update(i, |seg| seg.bytes = synced);
                }
            }
            bs
        }
    };

    let image_hash = ImageHash::from_digest(blake3::hash(exe_bytes.as_slice()));
    let mut consts_owned: Vec<LinkedConst> = Vec::with_capacity(consts.len());
    for i in 0usize..consts.len() {
        consts_owned.push(consts[i].clone());
    }

    Result::Ok(LinkedOutput {
        arch: cfg.arch,
        os: cfg.os,
        segments,
        symbols,
        fixups: linked_fixups,
        relocs: linked_relocs,
        placements,
        consts: consts_owned,
        trap_sites,
        frames,
        stack_need,
        requested_stack: cfg.requested_stack_bytes,
        entry_seg,
        entry_off,
        entry_vaddr,
        exe_bytes,
        image_hash,
        debug_sites,
    })
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Strictly sorted placements guarantee pairwise 64-bit `FunId` collision-freedom.
pub law sorted_placements_collision_free(
    placements: Seq<LinkedPlacement>,
    i: Nat,
    j: Nat,
)
    requires placements_sorted_unique(placements)
    requires i < j && j < placements.len()
    ensures placements.index_at(i).fid != placements.index_at(j).fid
    by crush([placements_sorted_unique]);
