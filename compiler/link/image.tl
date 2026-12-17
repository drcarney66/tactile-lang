//! Quoted kernel `Image` literal builder and `link_check`/`data_check` input assembler for
//! `door::link` and `tl-replay --check-exe FILE` (`compiler/link/image.tl`).:
//!
//! - Defines executable `#[derive(Quote)]` + `#[quote_of(pcb::layout::..)]` mirrors for `Image`,
//!   `Segment`, `Symbol`, `Fixup`, `RelocKind`, `LinkReloc`, `TaggedReloc`, `FunPlacement`, and
//!   `ConstEntry` obeying the kernel data rules (`Radix<u8>` byte maps, balanced `Tree` symbol
//!   and address maps, masked `Nat` word literals).
//! - Builds the exact `LinkCheckInput` fed to `pcb::layout::link::link_check` (and
//!   `pcb_native_check_link`) and `DataCheckInput` fed to `pcb::layout::data::data_check` (and
//!   `pcb_native_check_data`).
//! - Quotes both the `pcb::layout::isa::Image` literal (used inside `link_check`/`data_check` and
//!   `top_exe`) and the `tcb::spec::obj::image::Image` literal matched against `image(file)` by
//!   `tl-replay --check-exe FILE`.
//! - Submits per-function `Cert`s and the linked `ImageHash` to `door::door::link` to produce the
//!   kernel-checked `ProgCert`.

use crate::link::{
    FrameTableX, LinkedFixup, LinkedOutput, LinkedReloc, linked_output_valid,
    placements_sorted_unique,
};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::{Build, Name, Quote, TermId};
use door::door::link as door_link;
use door::types::{Cert, CertErr, Digest, ImageHash, ProgCert, SymId};
use ir::dialect::{
    ClauseName, ExternId, FunId, Radix, Tree, TyIx, Val, tree_entries_sorted,
};
use ir::prog::NatInf;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use machine::mir::layout::{LayoutTableX, layout_entries_sorted};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::Hash;
use std::tools::blake3;
use tcb::spec::obj::image::{ObjArch, ObjOs};
use tcb::spec::obj::reloc::{RelocKind, SegPerm};

// ---- Executable `pcb::layout::{isa, link, data}` Mirrors (`#[quote_of(..)]`) -----------------

/// Executable mirror of `pcb::layout::isa::ObjArch`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::ObjArch)]
pub enum ObjArchX {
    /// 64-bit ARM (`Pcb.ObjArch.Aarch64`).
    Aarch64,
    /// 64-bit x86 (`Pcb.ObjArch.X86_64`).
    X86_64,
}

impl ObjArchX {
    /// Converts `tcb::spec::obj::image::ObjArch` into `ObjArchX`.
    pub open(pub) fn from_tcb(a: ObjArch) -> (out: ObjArchX)
        ensures match a {
            ObjArch::A64 => out == ObjArchX::Aarch64,
            ObjArch::X64 => out == ObjArchX::X86_64,
        }
    {
        match a {
            ObjArch::A64 => ObjArchX::Aarch64,
            ObjArch::X64 => ObjArchX::X86_64,
        }
    }
}

/// Executable mirror of `pcb::layout::isa::ObjOs`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::ObjOs)]
pub enum ObjOsX {
    /// Apple macOS (`Pcb.ObjOs.Macos`).
    Macos,
    /// Linux static `ET_EXEC` (`Pcb.ObjOs.Linux`).
    Linux,
}

impl ObjOsX {
    /// Converts `tcb::spec::obj::image::ObjOs` into `ObjOsX`.
    pub open(pub) fn from_tcb(os: ObjOs) -> (out: ObjOsX)
        ensures match os {
            ObjOs::MacOs => out == ObjOsX::Macos,
            ObjOs::Linux => out == ObjOsX::Linux,
        }
    {
        match os {
            ObjOs::MacOs => ObjOsX::Macos,
            ObjOs::Linux => ObjOsX::Linux,
        }
    }
}

/// Executable mirror of `pcb::layout::isa::SegPerm` (`W xor X`).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::SegPerm)]
pub enum SegPermX {
    /// Read-only data (`Pcb.SegPerm.R`).
    R,
    /// Read-execute code (`Pcb.SegPerm.RX`).
    RX,
    /// Read-write data (`Pcb.SegPerm.RW`).
    RW,
}

impl SegPermX {
    /// Converts `tcb::spec::obj::reloc::SegPerm` into `SegPermX`.
    pub open(pub) fn from_tcb(p: SegPerm) -> (out: SegPermX)
        ensures match p {
            SegPerm::R => out == SegPermX::R,
            SegPerm::RX => out == SegPermX::RX,
            SegPerm::RW => out == SegPermX::RW,
        }
    {
        match p {
            SegPerm::R => SegPermX::R,
            SegPerm::RX => SegPermX::RX,
            SegPerm::RW => SegPermX::RW,
        }
    }
}

/// Executable mirror of `pcb::layout::isa::Segment` (quoting bytes as a 16-way `Radix<u8>` literal).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::layout::isa::Segment)]
pub struct SegmentX {
    /// Interned segment name (`pcb::spec::Name`).
    pub name: ClauseName,
    /// Static virtual base address (`slide == 0`).
    pub vaddr: u64,
    /// Initialized byte length present in the image file.
    pub filesz: u64,
    /// Total virtual memory length (`filesz <= memsz`).
    pub memsz: u64,
    /// Required page alignment in bytes.
    pub align: u64,
    /// Segment memory permissions (`W xor X`).
    pub perm: SegPermX,
    /// Random-access initialized segment bytes (`Radix<u8>` -> `Pcb.ByteMap`).
    pub bytes: Radix<u8>,
}

impl Drop for SegmentX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SegmentX {
            name: _,
            vaddr: _,
            filesz: _,
            memsz: _,
            align: _,
            perm: _,
            bytes,
        } = self;
        let _ = bytes;
    }
}

/// Executable mirror of `pcb::layout::isa::Fixup` (macOS chained rebase/bind; empty on Linux).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::Fixup)]
pub enum FixupX {
    /// 64-bit chained rebase `(seg_idx, off, target_vaddr)`.
    Rebase64(u32, u64, u64),
    /// 64-bit chained bind `(seg_idx, off, ext)`.
    Bind64(u32, u64, ExternId),
}

/// Executable mirror of `pcb::layout::isa::Symbol` (`Tree<SymId, SymbolX>`).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::isa::Symbol)]
pub struct SymbolX {
    /// Dense symbol-table identifier.
    pub id: SymId,
    /// Interned link symbol name (`pcb::spec::Name`).
    pub name: ClauseName,
    /// Segment index holding this symbol when `defined == true`.
    pub seg_idx: u32,
    /// Byte offset inside `seg_idx`.
    pub off: u64,
    /// Symbol byte span.
    pub size: u64,
    /// Whether defined inside the image (`false` for macOS `libSystem` imports).
    pub defined: bool,
    /// Whether this symbol names executable code.
    pub is_code: bool,
    /// Associated internal `FunId`, if any.
    pub fun_id: Option<FunId>,
    /// Associated imported `ExternId`, if any.
    pub ext_id: Option<ExternId>,
}

/// Executable mirror of `pcb::layout::isa::Image`.
///
/// Field layout matches `pcb::layout::isa::Image` 1-to-1 in exact order so `#[derive(Quote)]`
/// emits `Radix<Segment>` and balanced `Tree<SymId, Symbol>` literals directly.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::layout::isa::Image)]
pub struct ImageX {
    /// Target CPU architecture.
    pub arch: ObjArchX,
    /// Target OS container format.
    pub os: ObjOsX,
    /// Dense indexed loadable segments (`0 ..< num_segments`).
    pub segments: Radix<SegmentX>,
    /// Number of loadable segments (`segments.len()`).
    pub num_segments: u32,
    /// Balanced-tree symbol table keyed by `SymId`.
    pub syms: Tree<SymId, SymbolX>,
    /// Sequential loader fixup list (empty on Linux static `ET_EXEC`).
    pub fixups: Vec<FixupX>,
    /// Segment index of `_start` / entry.
    pub entry_seg: u32,
    /// Byte offset of entry within `entry_seg`.
    pub entry_off: u64,
    /// Requested main-thread stack size embedded in the image header.
    pub requested_stack: u64,
}

impl Drop for ImageX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ImageX {
            arch: _,
            os: _,
            segments,
            num_segments: _,
            syms,
            fixups,
            entry_seg: _,
            entry_off: _,
            requested_stack: _,
        } = self;
        let _ = (segments, syms, fixups);
    }
}

/// Executable mirror of `pcb::layout::link::RelocKind`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::link::RelocKind)]
pub enum PcbRelocKindX {
    /// AArch64 26-bit PC-relative call/branch (`bl`/`b`).
    A64Call26,
    /// AArch64 `adrp` + `add` low-12 page-relative pair with byte delta to `add`.
    A64AdrpAddLo12(u32),
    /// AArch64 `adrp` + `ldr` low-12 page-relative pair with `(delta_bytes, log2_scale)`.
    A64AdrpLdrLo12(u32, u8),
    /// x86-64 32-bit PC-relative displacement.
    X64Pc32,
    /// x86-64 32-bit PLT/call PC-relative displacement.
    X64Plt32,
    /// 64-bit absolute pointer slot (backed by a chained fixup on macOS).
    Abs64,
}

/// Executable mirror of `pcb::layout::link::LinkReloc`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::link::LinkReloc)]
pub struct LinkRelocX {
    /// Segment index containing the relocated site.
    pub seg_idx: u32,
    /// Byte offset inside `seg_idx`.
    pub off: u64,
    /// Relocation encoding kind.
    pub kind: PcbRelocKindX,
    /// Referenced symbol identifier in `ImageX.syms`.
    pub target: SymId,
    /// Byte addend applied to target symbol address.
    pub addend: u64,
}

/// Executable mirror of `pcb::layout::link::TaggedReloc`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::link::TaggedReloc)]
pub struct TaggedRelocX {
    /// Underlying relocation record.
    pub reloc: LinkRelocX,
    /// Optional index into `ImageX.fixups` / `fixup_map` for macOS chained fixups.
    pub fixup_idx: Option<u32>,
}

/// Executable mirror of `pcb::layout::link::FunPlacement`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::layout::link::FunPlacement)]
pub struct FunPlacementX {
    /// Certified 64-bit function identifier.
    pub fid: FunId,
    /// Symbol-table identifier exported or defined for this function.
    pub sym_id: SymId,
    /// Executable segment index in `ImageX.segments`.
    pub seg_idx: u32,
    /// Starting byte offset of the function's code slice within `seg_idx`.
    pub code_off: u64,
    /// Byte length of the function's code slice.
    pub code_len: u64,
}

/// Executable mirror of `pcb::layout::data::ConstEntry`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::layout::data::ConstEntry)]
pub struct ConstEntryX {
    /// Symbol-table identifier naming this constant in `ImageX.syms`.
    pub sym_id: SymId,
    /// Segment index holding the constant's bytes.
    pub seg_idx: u32,
    /// Byte offset inside `seg_idx`.
    pub off: u64,
    /// Topological type index in `LayoutTable`.
    pub ty: TyIx,
    /// Core `Val` literal represented by the segment bytes.
    pub val: Val,
    /// Whether this constant must reside in an immutable (`R`) segment.
    pub require_read_only: bool,
    /// Optional index into `fixup_map` when the constant encodes a pointer.
    pub ptr_fixup_idx: Option<u32>,
}

impl Drop for ConstEntryX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ConstEntryX {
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

// ---- `link_check`, `data_check`, and `tl-replay --check-exe` Bundles --------------------------------

/// Errors returned while constructing quoted kernel `Image` literals or checker input bundles.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ImageBuildErr {
    /// Segment count, byte offset, or type count exceeded 32-bit index bounds.
    IndexOverflow,
    /// A relocation could not be mapped to a `PcbRelocKindX` (e.g. unpaired `A64AddLo12`).
    UnpairedReloc,
    /// Constant backing address or function address map could not be constructed cleanly.
    AddressMapInvalid,
    /// Target `TermArena` lacked capacity to quote the `Image` literal.
    QuoteCapacityExceeded,
    /// `LinkedOutput` violated `linked_output_valid` preconditions.
    InvalidLinkedOutput,
}

/// Complete quoted input bundle for `pcb::layout::link::link_check` and `pcb_native_check_link`.
#[derive(Clone, Eq)]
pub struct LinkCheckInput {
    /// Executable mirror of `pcb::layout::isa::Image`.
    pub image: ImageX,
    /// Dense `Radix<FixupX>` mirror of `image.fixups` for O(1) indexed fixup lookups.
    pub fixup_map: Radix<FixupX>,
    /// All tagged relocation records verified by `check_all_relocs`.
    pub relocs: Vec<TaggedRelocX>,
    /// Balanced `Tree<FunId, Radix<u8>>` mapping each certified function to its object slice bytes.
    pub obj_slices: Tree<FunId, Radix<u8>>,
    /// Strictly `FunId`-sorted function placements verified by `check_placements_sorted`.
    pub placements: Vec<FunPlacementX>,
}

impl Drop for LinkCheckInput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkCheckInput {
            image,
            fixup_map,
            relocs,
            obj_slices,
            placements,
        } = self;
        let _ = (image, fixup_map, relocs, obj_slices, placements);
    }
}

/// Complete quoted input bundle for `pcb::layout::data::data_check` and `pcb_native_check_data`.
#[derive(Clone, Eq)]
pub struct DataCheckInput {
    /// Executable mirror of `pcb::layout::isa::Image`.
    pub image: ImageX,
    /// Dense `Radix<FixupX>` mirror of `image.fixups`.
    pub fixup_map: Radix<FixupX>,
    /// Topological `LayoutTableX` validated by `wf_layout`.
    pub layouts: LayoutTableX,
    /// Topological type bound `num_tys == layouts.len()`.
    pub num_tys: u32,
    /// Balanced `Tree<u64, (u32, u32)>` mapping read-only constant vaddrs to `(seg_idx, off)`.
    pub ro_addrs: Tree<u64, (u32, u32)>,
    /// Balanced `Tree<FunId, (u32, u32)>` mapping function IDs to `(code_seg_idx, code_off)`.
    pub fn_addrs: Tree<FunId, (u32, u32)>,
    /// Constant literal entries verified by `check_all_consts` against `CoreValRepr`.
    pub consts: Vec<ConstEntryX>,
}

impl Drop for DataCheckInput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DataCheckInput {
            image,
            fixup_map,
            layouts,
            num_tys: _,
            ro_addrs,
            fn_addrs,
            consts,
        } = self;
        let _ = (image, fixup_map, layouts, ro_addrs, fn_addrs, consts);
    }
}

/// Complete release verification bundle binding the shipped executable file on disk to its quoted
/// `tcb::spec::obj::Image` literal (checked by `tl-replay --check-exe FILE`), its `pcb` `link_check`
/// and `data_check` inputs, and its certified `FrameTableX`.
#[derive(Clone, Eq)]
pub struct CheckExeBundle {
    /// Content digest of the exact shipped executable bytes (`exe_bytes`).
    pub exe_digest: Digest,
    /// Canonical `ImageHash` passed to `door::link`.
    pub image_hash: ImageHash,
    /// Quoted kernel `TermId` of the `tcb::spec::obj::image::Image` literal for `--check-exe`.
    pub quoted_tcb_image: TermId,
    /// Quoted kernel `TermId` of the `pcb::layout::isa::Image` literal for `link_check`/`data_check`.
    pub quoted_pcb_image: TermId,
    /// Inputs for `pcb::layout::link::link_check` and native pre-check.
    pub link_input: LinkCheckInput,
    /// Inputs for `pcb::layout::data::data_check` and native pre-check.
    pub data_input: DataCheckInput,
    /// Certified `FrameTableX` printed alongside `exe_satisfies`.
    pub frames: FrameTableX,
    /// Static call-tree stack bound (`NatInf`).
    pub stack_need: NatInf,
    /// Requested stack size embedded in the executable header.
    pub requested_stack: u64,
}

impl Drop for CheckExeBundle {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CheckExeBundle {
            exe_digest: _,
            image_hash: _,
            quoted_tcb_image: _,
            quoted_pcb_image: _,
            link_input,
            data_input,
            frames,
            stack_need: _,
            requested_stack: _,
        } = self;
        let _ = (link_input, data_input, frames);
    }
}

// ---- Ghost Coherence Predicates ---------------------------------------------------------------------

/// Ghost coherence predicate for `CheckExeBundle`: `image_hash` matches `exe_digest`, `fixup_map`
/// agrees with `image.fixups`, `obj_slices` and address trees are sorted, `layouts` is sorted,
/// and Linux images carry zero fixups.
pub open(pub) ghost fn check_exe_bundle_coherent(b: &CheckExeBundle) -> Prop {
    b.image_hash == ImageHash::from_digest(b.exe_digest)
        && b.link_input.image.num_segments as Nat == b.link_input.image.segments.view().len()
        && b.link_input.fixup_map.view() == b.link_input.image.fixups.view()
        && b.data_input.fixup_map.view() == b.data_input.image.fixups.view()
        && tree_entries_sorted(b.link_input.image.syms.view())
        && tree_entries_sorted(b.link_input.obj_slices.view())
        && tree_entries_sorted(b.data_input.ro_addrs.view())
        && tree_entries_sorted(b.data_input.fn_addrs.view())
        && tree_entries_sorted(b.frames.entries.view())
        && layout_entries_sorted(b.data_input.layouts.view())
        && (b.link_input.image.os != ObjOsX::Linux || b.link_input.image.fixups.view().len() == 0)
        && forall i: Nat, j: Nat {
            (i < j && j < b.link_input.placements.view().len())
                ==> b.link_input.placements.view().index_at(i).fid.0
                    < b.link_input.placements.view().index_at(j).fid.0
        }
}

// ---- Internal Kernel-Literal Quoting Helpers (`Build`) ---------------------------------------

/// Interns a multi-component hierarchical Lean constant name and returns `Const { name, [] }`.
fn quote_const<B: Build>(b: &mut B, segs: &[&str]) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let mut name = Name::anonymous();
    for i in 0usize..segs.len() {
        name.push_str(segs[i]);
    }
    let nid = b.intern_name(&name);
    b.const_term(nid, &[])
}

/// Quotes a `bool` into `Bool.true` or `Bool.false`.
fn quote_bool<B: Build>(b: &mut B, v: bool) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    if v {
        quote_const(b, &["Bool", "true"])
    } else {
        quote_const(b, &["Bool", "false"])
    }
}

/// Quotes a `u8` into `UInt8.ofNat (NatLit v)`.
fn quote_u8<B: Build>(b: &mut B, v: u8) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let head = quote_const(b, &["UInt8", "ofNat"]);
    let lit = b.nat_lit(v as u64);
    b.app(head, lit)
}

/// Quotes a `u32` into `UInt32.ofNat (NatLit v)`.
fn quote_u32<B: Build>(b: &mut B, v: u32) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let head = quote_const(b, &["UInt32", "ofNat"]);
    let lit = b.nat_lit(v as u64);
    b.app(head, lit)
}

/// Quotes a `u64` into `UInt64.ofNat (NatLit v)`.
fn quote_u64<B: Build>(b: &mut B, v: u64) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let head = quote_const(b, &["UInt64", "ofNat"]);
    let lit = b.nat_lit(v);
    b.app(head, lit)
}

/// Quotes a non-negative integer into `Int.ofNat (NatLit v)`.
fn quote_int_nonneg<B: Build>(b: &mut B, v: u64) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let head = quote_const(b, &["Int", "ofNat"]);
    let lit = b.nat_lit(v);
    b.app(head, lit)
}

/// Quotes an `Option<TermId>` into `Option.none elem_ty` or `Option.some elem_ty val`.
fn quote_option<B: Build>(
    b: &mut B,
    elem_ty: TermId,
    val: Option<TermId>,
) -> (tid: TermId) with B::E + Alloc
    requires b.valid_term(elem_ty)
    ensures b.valid_term(tid)
{
    match val {
        Option::None => {
            let none_c = quote_const(b, &["Option", "none"]);
            b.app(none_c, elem_ty)
        }
        Option::Some(v) => {
            let some_c = quote_const(b, &["Option", "some"]);
            b.app_many(some_c, &[elem_ty, v])
        }
    }
}

/// Quotes a slice of `TermId` elements into a Lean `List elem_ty` literal (`List.nil` / `List.cons`).
fn quote_list<B: Build>(
    b: &mut B,
    elem_ty: TermId,
    elems: &[TermId],
) -> (tid: TermId) with B::E + Alloc
    requires b.valid_term(elem_ty)
    ensures b.valid_term(tid)
{
    let nil_c = quote_const(b, &["List", "nil"]);
    let cons_c = quote_const(b, &["List", "cons"]);
    let mut acc = b.app(nil_c, elem_ty);
    let cons_ty = b.app(cons_c, elem_ty);
    for k in 0usize..elems.len() {
        let idx = (elems.len() - 1usize) - k;
        acc = b.app_many(cons_ty, &[elems[idx], acc]);
    }
    acc
}

/// Quotes a dense slice of `TermId` elements into a fixed-height 16-way `Pcb.Radix` literal
/// (`Pcb.Radix.empty`, `Pcb.Radix.leaf`, `Pcb.Radix.node`, the kernel data rules /).
fn quote_radix16<B: Build>(
    b: &mut B,
    elem_ty: TermId,
    elems: &[TermId],
) -> (tid: TermId) with B::E + Alloc
    requires b.valid_term(elem_ty)
    ensures b.valid_term(tid)
{
    let empty_c = quote_const(b, &["Pcb", "Radix", "empty"]);
    let empty_t = b.app(empty_c, elem_ty);
    if elems.len() == 0usize {
        return empty_t;
    }
    let leaf_c = quote_const(b, &["Pcb", "Radix", "leaf"]);
    let leaf_ty = b.app(leaf_c, elem_ty);
    if elems.len() == 1usize {
        return b.app(leaf_ty, elems[0usize]);
    }

    let node_c = quote_const(b, &["Pcb", "Radix", "node"]);
    let node_ty = b.app(node_c, elem_ty);

    let mut cur: Vec<(TermId, u64)> = Vec::with_capacity(elems.len());
    for i in 0usize..elems.len() {
        let lf = b.app(leaf_ty, elems[i]);
        cur.push((lf, 1u64));
    }

    // Bottom-up 16-way grouping converges in <= 16 levels for any 64-bit `usize` length.
    for _level in 0usize..16usize {
        if cur.len() <= 1usize {
            break;
        }
        let groups = (cur.len() + 15usize) / 16usize;
        let mut next: Vec<(TermId, u64)> = Vec::with_capacity(groups);
        for g in 0usize..groups {
            let base = g * 16usize;
            let mut sz: u64 = 0u64;
            let mut children: Vec<TermId> = Vec::with_capacity(16usize);
            for slot in 0usize..16usize {
                let idx = base + slot;
                if idx < cur.len() {
                    children.push(cur[idx].0);
                    sz += cur[idx].1;
                } else {
                    children.push(empty_t);
                }
            }
            let sz_lit = b.nat_lit(sz);
            let mut node = b.app(node_ty, sz_lit);
            for slot in 0usize..16usize {
                node = b.app(node, children[slot]);
            }
            next.push((node, sz));
        }
        cur = next;
    }
    cur[0usize].0
}

/// Recursively builds a balanced `Pcb.Tree` literal over sorted slice `pairs[lo..hi)`.
fn quote_balanced_tree_range<B: Build>(
    b: &mut B,
    leaf_term: TermId,
    node_head: TermId,
    pairs: &[(TermId, TermId)],
    lo: usize,
    hi: usize,
) -> (tid: TermId) with B::E + Alloc
    requires lo <= hi && hi <= pairs.len()
    requires b.valid_term(leaf_term) && b.valid_term(node_head)
    ensures b.valid_term(tid)
    decreases hi - lo
{
    if lo == hi {
        return leaf_term;
    }
    let mid = lo + ((hi - lo) / 2usize);
    let left = quote_balanced_tree_range(b, leaf_term, node_head, pairs, lo, mid);
    let right = quote_balanced_tree_range(b, leaf_term, node_head, pairs, mid + 1usize, hi);
    b.app_many(node_head, &[left, pairs[mid].0, pairs[mid].1, right])
}

/// Quotes a sorted `(key, val)` pair slice into a balanced `Pcb.Tree key_ty val_ty` literal.
fn quote_balanced_tree<B: Build>(
    b: &mut B,
    key_ty: TermId,
    val_ty: TermId,
    pairs: &[(TermId, TermId)],
) -> (tid: TermId) with B::E + Alloc
    requires b.valid_term(key_ty) && b.valid_term(val_ty)
    ensures b.valid_term(tid)
{
    let leaf_c = quote_const(b, &["Pcb", "Tree", "leaf"]);
    let leaf_term = b.app_many(leaf_c, &[key_ty, val_ty]);
    let node_c = quote_const(b, &["Pcb", "Tree", "node"]);
    let node_head = b.app_many(node_c, &[key_ty, val_ty]);
    quote_balanced_tree_range(b, leaf_term, node_head, pairs, 0usize, pairs.len())
}

/// Quotes a byte slice into a `Pcb.ByteMap` (`Pcb.Radix UInt8`) literal.
fn quote_byte_map<B: Build>(b: &mut B, bytes: &[u8]) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let u8_ty = quote_const(b, &["UInt8"]);
    let mut terms: Vec<TermId> = Vec::with_capacity(bytes.len());
    for i in 0usize..bytes.len() {
        terms.push(quote_u8(b, bytes[i]));
    }
    quote_radix16(b, u8_ty, terms.as_slice())
}

/// Quotes a `Pcb.SymId` literal (`Pcb.SymId.mk (UInt32.ofNat id.0)`).
fn quote_pcb_sym_id<B: Build>(b: &mut B, id: SymId) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let mk = quote_const(b, &["Pcb", "SymId", "mk"]);
    let raw = quote_u32(b, id.0);
    b.app(mk, raw)
}

/// Quotes a `Pcb.Segment` literal (`Pcb.Segment.mk name vaddr filesz memsz align perm bytes`).
fn quote_pcb_segment<B: Build>(b: &mut B, seg: &SegmentX) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let mk = quote_const(b, &["Pcb", "Segment", "mk"]);
    let name_mk = quote_const(b, &["Pcb", "Name", "mk"]);
    let name_raw = b.nat_lit(seg.name.raw());
    let name_t = b.app(name_mk, name_raw);
    let vaddr_t = b.nat_lit(seg.vaddr);
    let filesz_t = b.nat_lit(seg.filesz);
    let memsz_t = b.nat_lit(seg.memsz);
    let align_t = b.nat_lit(seg.align);
    let perm_t = match seg.perm {
        SegPermX::R => quote_const(b, &["Pcb", "SegPerm", "R"]),
        SegPermX::RX => quote_const(b, &["Pcb", "SegPerm", "RX"]),
        SegPermX::RW => quote_const(b, &["Pcb", "SegPerm", "RW"]),
    };
    let bytes_t = quote_byte_map(b, seg.bytes.as_slice());
    b.app_many(mk, &[name_t, vaddr_t, filesz_t, memsz_t, align_t, perm_t, bytes_t])
}

/// Quotes a `Pcb.Symbol` literal (`Pcb.Symbol.mk id name seg_idx off size defined is_code fun_id ext_id`).
fn quote_pcb_symbol<B: Build>(b: &mut B, sym: &SymbolX) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    let mk = quote_const(b, &["Pcb", "Symbol", "mk"]);
    let id_t = quote_pcb_sym_id(b, sym.id);
    let name_mk = quote_const(b, &["Pcb", "Name", "mk"]);
    let name_raw = b.nat_lit(sym.name.raw());
    let name_t = b.app(name_mk, name_raw);
    let seg_idx_t = b.nat_lit(sym.seg_idx as u64);
    let off_t = b.nat_lit(sym.off);
    let size_t = b.nat_lit(sym.size);
    let def_t = quote_bool(b, sym.defined);
    let code_t = quote_bool(b, sym.is_code);

    let fun_id_ty = quote_const(b, &["Pcb", "FunId"]);
    let fun_id_val = match sym.fun_id {
        Option::Some(fid) => {
            let fid_mk = quote_const(b, &["Pcb", "FunId", "mk"]);
            let fid_raw = quote_u64(b, fid.raw());
            Option::Some(b.app(fid_mk, fid_raw))
        }
        Option::None => Option::None,
    };
    let fun_id_t = quote_option(b, fun_id_ty, fun_id_val);

    let ext_id_ty = quote_const(b, &["Pcb", "ExternId"]);
    let ext_id_val = match sym.ext_id {
        Option::Some(eid) => {
            let eid_mk = quote_const(b, &["Pcb", "ExternId", "mk"]);
            let eid_raw = quote_u64(b, eid.raw());
            Option::Some(b.app(eid_mk, eid_raw))
        }
        Option::None => Option::None,
    };
    let ext_id_t = quote_option(b, ext_id_ty, ext_id_val);

    b.app_many(
        mk,
        &[id_t, name_t, seg_idx_t, off_t, size_t, def_t, code_t, fun_id_t, ext_id_t],
    )
}

/// Quotes a `Pcb.Fixup` literal (`Pcb.Fixup.Rebase64` or `Pcb.Fixup.Bind64`).
fn quote_pcb_fixup<B: Build>(b: &mut B, fx: FixupX) -> (tid: TermId) with B::E + Alloc
    ensures b.valid_term(tid)
{
    match fx {
        FixupX::Rebase64(seg_idx, off, target_vaddr) => {
            let mk = quote_const(b, &["Pcb", "Fixup", "Rebase64"]);
            let s_t = b.nat_lit(seg_idx as u64);
            let o_t = b.nat_lit(off);
            let t_t = b.nat_lit(target_vaddr);
            b.app_many(mk, &[s_t, o_t, t_t])
        }
        FixupX::Bind64(seg_idx, off, ext) => {
            let mk = quote_const(b, &["Pcb", "Fixup", "Bind64"]);
            let s_t = b.nat_lit(seg_idx as u64);
            let o_t = b.nat_lit(off);
            let eid_mk = quote_const(b, &["Pcb", "ExternId", "mk"]);
            let eid_raw = quote_u64(b, ext.raw());
            let ext_t = b.app(eid_mk, eid_raw);
            b.app_many(mk, &[s_t, o_t, ext_t])
        }
    }
}

/// Quotes a `tcb::spec::obj::reloc::Segment` literal zero-extended to `mem_size`.
fn quote_tcb_segment<B: Build>(
    b: &mut B,
    vaddr: u64,
    mem_size: u64,
    bytes: &[u8],
    perm: SegPerm,
) -> (r: Result<TermId, ImageBuildErr>) with B::E + Alloc
    ensures match r {
        Result::Ok(tid) => b.valid_term(tid),
        Result::Err(_) => true,
    }
{
    if (bytes.len() as u64) > mem_size || mem_size > (usize::MAX as u64) {
        return Result::Err(ImageBuildErr::InvalidLinkedOutput);
    }
    let u8_ty = quote_const(b, &["UInt8"]);
    let total = usize::narrow(mem_size);
    let mut byte_terms: Vec<TermId> = Vec::with_capacity(total);
    for i in 0usize..bytes.len() {
        byte_terms.push(quote_u8(b, bytes[i]));
    }
    let zero_u8 = quote_u8(b, 0u8);
    for _ in bytes.len()..total {
        byte_terms.push(zero_u8);
    }
    let bytes_list = quote_list(b, u8_ty, byte_terms.as_slice());
    let perm_t = match perm {
        SegPerm::RX => quote_const(b, &["Tcb", "Spec", "Obj", "SegPerm", "RX"]),
        SegPerm::R => quote_const(b, &["Tcb", "Spec", "Obj", "SegPerm", "R"]),
        SegPerm::RW => quote_const(b, &["Tcb", "Spec", "Obj", "SegPerm", "RW"]),
    };
    let mk = quote_const(b, &["Tcb", "Spec", "Obj", "Segment", "mk"]);
    let vaddr_t = quote_u64(b, vaddr);
    let msz_t = quote_u64(b, mem_size);
    Result::Ok(b.app_many(mk, &[vaddr_t, msz_t, bytes_list, perm_t]))
}

// ---- Builders, Quoters, and `door::link` Bridge -----------------------------------------------------

/// Deterministically interns an ASCII/UTF-8 symbol or segment name into `ClauseName` (`pcb::spec::Name`).
pub fn intern_image_name(name: &[u8]) -> (id: ClauseName)
    ensures true
{
    let d = blake3::hash(name);
    let bs = d.as_bytes();
    let w: u64 = (bs[0] as u64)
        | ((bs[1] as u64) << 8u32)
        | ((bs[2] as u64) << 16u32)
        | ((bs[3] as u64) << 24u32)
        | ((bs[4] as u64) << 32u32)
        | ((bs[5] as u64) << 40u32)
        | ((bs[6] as u64) << 48u32)
        | ((bs[7] as u64) << 56u32);
    ClauseName::from_raw(w)
}

/// Converts a finalized `LinkedReloc` into a `PcbRelocKindX` accepted by `pcb::layout::link::link_check`.
pub open(pub) fn linked_reloc_to_pcb_kind(r: LinkedReloc) -> (res: Result<PcbRelocKindX, ImageBuildErr>)
    ensures match res {
        Result::Ok(_) => true,
        Result::Err(e) => e == ImageBuildErr::UnpairedReloc,
    }
{
    match r.kind {
        RelocKind::A64Call26 => Result::Ok(PcbRelocKindX::A64Call26),
        RelocKind::A64AdrpHi21 => Result::Ok(PcbRelocKindX::A64AdrpAddLo12(r.pair_delta_bytes)),
        RelocKind::A64LdrLo12(scale) => {
            Result::Ok(PcbRelocKindX::A64AdrpLdrLo12(r.pair_delta_bytes, scale))
        }
        RelocKind::X64Pc32 => Result::Ok(PcbRelocKindX::X64Pc32),
        RelocKind::X64Plt32 => Result::Ok(PcbRelocKindX::X64Plt32),
        RelocKind::Abs64 => Result::Ok(PcbRelocKindX::Abs64),
        RelocKind::A64AddLo12 => Result::Err(ImageBuildErr::UnpairedReloc),
    }
}

/// Builds the executable `ImageX` mirror (`#[quote_of(pcb::layout::isa::Image)]`) from `out`.
pub fn build_pcb_image(out: &LinkedOutput) -> (r: Result<ImageX, ImageBuildErr>) with Alloc
    requires linked_output_valid(out)
    ensures match r {
        Result::Ok(img) => img.os == ObjOsX::from_tcb(out.os)
            && img.arch == ObjArchX::from_tcb(out.arch)
            && (img.num_segments as usize) == out.segments.len()
            && tree_entries_sorted(img.syms.view())
            && (img.os != ObjOsX::Linux || img.fixups.len() == 0usize),
        Result::Err(_) => true,
    }
{
    let num_segs = out.segments.len();
    if num_segs == 0usize || num_segs > (u32::MAX as usize) {
        return Result::Err(ImageBuildErr::IndexOverflow);
    }
    if out.os == ObjOs::Linux && out.fixups.len() != 0usize {
        return Result::Err(ImageBuildErr::InvalidLinkedOutput);
    }

    let mut seg_slots: Vec<SegmentX> = Vec::with_capacity(num_segs);
    for i in 0usize..num_segs {
        let s = &out.segments[i];
        seg_slots.push(SegmentX {
            name: intern_image_name(s.name.as_bytes()),
            vaddr: s.vaddr,
            filesz: s.file_size,
            memsz: s.mem_size,
            align: s.align,
            perm: SegPermX::from_tcb(s.perm),
            bytes: Radix::from_vec(s.bytes.clone()),
        });
    }

    // Build `SymId`-sorted symbol table for balanced `Tree<SymId, SymbolX>` quoting.
    let mut sym_entries: Vec<(SymId, SymbolX)> = Vec::with_capacity(out.symbols.len());
    for i in 0usize..out.symbols.len() {
        let sym = &out.symbols[i];
        sym_entries.push((
            sym.id,
            SymbolX {
                id: sym.id,
                name: intern_image_name(sym.name.as_bytes()),
                seg_idx: sym.seg_idx,
                off: sym.off,
                size: sym.size,
                defined: sym.defined,
                is_code: sym.is_code,
                fun_id: sym.fun_id,
                ext_id: sym.ext_id,
            },
        ));
    }
    for i in 1usize..sym_entries.len() {
        let mut k = i;
        while k > 0usize && sym_entries[k - 1usize].0.0 > sym_entries[k].0.0
            decreases k
        {
            sym_entries.swap(k - 1usize, k);
            k -= 1usize;
        }
    }
    for i in 1usize..sym_entries.len() {
        if sym_entries[i - 1usize].0.0 == sym_entries[i].0.0 {
            return Result::Err(ImageBuildErr::InvalidLinkedOutput);
        }
    }
    let syms = Tree::from_sorted(sym_entries);

    let mut fixups: Vec<FixupX> = Vec::with_capacity(out.fixups.len());
    for i in 0usize..out.fixups.len() {
        let fx = match out.fixups[i] {
            LinkedFixup::Rebase64 { seg_idx, off, vaddr: _, target_vaddr } => {
                FixupX::Rebase64(seg_idx, off, target_vaddr)
            }
            LinkedFixup::Bind64 { seg_idx, off, vaddr: _, sym: _, ext } => {
                FixupX::Bind64(seg_idx, off, ext)
            }
        };
        fixups.push(fx);
    }

    Result::Ok(ImageX {
        arch: ObjArchX::from_tcb(out.arch),
        os: ObjOsX::from_tcb(out.os),
        segments: Radix::from_vec(seg_slots),
        num_segments: u32::narrow(num_segs),
        syms,
        fixups,
        entry_seg: out.entry_seg,
        entry_off: out.entry_off,
        requested_stack: out.requested_stack,
    })
}

/// Builds the complete `LinkCheckInput` for `pcb::layout::link::link_check` and `pcb_native_check_link`.
pub fn build_link_check_input(
    out: &LinkedOutput,
) -> (r: Result<LinkCheckInput, ImageBuildErr>) with Alloc
    requires linked_output_valid(out)
    requires placements_sorted_unique(out.placements.view())
    ensures match r {
        Result::Ok(inp) => tree_entries_sorted(inp.image.syms.view())
            && tree_entries_sorted(inp.obj_slices.view())
            && inp.placements.len() == out.placements.len()
            && inp.fixup_map.len() == inp.image.fixups.len(),
        Result::Err(_) => true,
    }
{
    let image = build_pcb_image(out)?;
    let fixup_map = Radix::from_vec(image.fixups.clone());

    let mut relocs: Vec<TaggedRelocX> = Vec::with_capacity(out.relocs.len());
    for i in 0usize..out.relocs.len() {
        let r = out.relocs[i];
        let pcb_kind = linked_reloc_to_pcb_kind(r)?;
        relocs.push(TaggedRelocX {
            reloc: LinkRelocX {
                seg_idx: r.seg_idx,
                off: r.off,
                kind: pcb_kind,
                target: r.target,
                addend: r.addend,
            },
            fixup_idx: r.fixup_idx,
        });
    }

    // Verify `out.placements` is strictly ascending by `FunId.0` and build both `placements` and
    // `obj_slices: Tree<FunId, Radix<u8>>` in strictly sorted order.
    let mut placements: Vec<FunPlacementX> = Vec::with_capacity(out.placements.len());
    let mut slice_entries: Vec<(FunId, Radix<u8>)> = Vec::with_capacity(out.placements.len());
    for i in 0usize..out.placements.len() {
        let p = &out.placements[i];
        if i > 0usize && out.placements[i - 1usize].fid.0 >= p.fid.0 {
            return Result::Err(ImageBuildErr::InvalidLinkedOutput);
        }
        placements.push(FunPlacementX {
            fid: p.fid,
            sym_id: p.sym_id,
            seg_idx: p.seg_idx,
            code_off: p.code_off,
            code_len: p.code_len,
        });
        slice_entries.push((p.fid, Radix::from_vec(p.obj_slice_bytes.clone())));
    }
    let obj_slices = Tree::from_sorted(slice_entries);

    Result::Ok(LinkCheckInput {
        image,
        fixup_map,
        relocs,
        obj_slices,
        placements,
    })
}

/// Builds the complete `DataCheckInput` for `pcb::layout::data::data_check` and `pcb_native_check_data`.
pub fn build_data_check_input(
    out: &LinkedOutput,
    layouts: LayoutTableX,
) -> (r: Result<DataCheckInput, ImageBuildErr>) with Alloc
    requires linked_output_valid(out)
    requires layout_entries_sorted(layouts.view())
    ensures match r {
        Result::Ok(inp) => tree_entries_sorted(inp.ro_addrs.view())
            && tree_entries_sorted(inp.fn_addrs.view())
            && layout_entries_sorted(inp.layouts.view())
            && (inp.num_tys as usize) == inp.layouts.len()
            && inp.consts.len() == out.consts.len(),
        Result::Err(_) => true,
    }
{
    let num_tys_u = layouts.len();
    if num_tys_u > (u32::MAX as usize) {
        return Result::Err(ImageBuildErr::IndexOverflow);
    }
    let image = build_pcb_image(out)?;
    let fixup_map = Radix::from_vec(image.fixups.clone());

    // Build `ro_addrs: Tree<u64, (u32, u32)>` for every constant residing in an immutable (`R`/`RX`) segment.
    let mut ro_raw: Vec<(u64, (u32, u32))> = Vec::new();
    let mut consts: Vec<ConstEntryX> = Vec::with_capacity(out.consts.len());
    for i in 0usize..out.consts.len() {
        let c = &out.consts[i];
        let seg_i = c.seg_idx as usize;
        if seg_i >= out.segments.len() {
            return Result::Err(ImageBuildErr::AddressMapInvalid);
        }
        let seg = &out.segments[seg_i];
        if seg.perm != SegPerm::RW {
            if c.off > seg.file_size || c.off > (u32::MAX as u64) {
                return Result::Err(ImageBuildErr::IndexOverflow);
            }
            let va = match seg.vaddr.checked_add(c.off) {
                Option::Some(v) => v,
                Option::None => return Result::Err(ImageBuildErr::AddressMapInvalid),
            };
            ro_raw.push((va, (c.seg_idx, u32::narrow(c.off))));
        } else if c.require_read_only {
            return Result::Err(ImageBuildErr::AddressMapInvalid);
        }
        consts.push(ConstEntryX {
            sym_id: c.sym_id,
            seg_idx: c.seg_idx,
            off: c.off,
            ty: c.ty,
            val: c.val.clone(),
            require_read_only: c.require_read_only,
            ptr_fixup_idx: c.ptr_fixup_idx,
        });
    }

    // Sort and deduplicate `ro_raw` by `vaddr` ascending (refusing conflicting targets).
    for i in 1usize..ro_raw.len() {
        let mut k = i;
        while k > 0usize && ro_raw[k - 1usize].0 > ro_raw[k].0
            decreases k
        {
            ro_raw.swap(k - 1usize, k);
            k -= 1usize;
        }
    }
    let mut ro_dedup: Vec<(u64, (u32, u32))> = Vec::with_capacity(ro_raw.len());
    for i in 0usize..ro_raw.len() {
        if ro_dedup.len() > 0usize && ro_dedup[ro_dedup.len() - 1usize].0 == ro_raw[i].0 {
            if ro_dedup[ro_dedup.len() - 1usize].1 != ro_raw[i].1 {
                return Result::Err(ImageBuildErr::AddressMapInvalid);
            }
        } else {
            ro_dedup.push(ro_raw[i]);
        }
    }
    let ro_addrs = Tree::from_sorted(ro_dedup);

    // Build `fn_addrs: Tree<FunId, (u32, u32)>` from certified placements and defined code symbols.
    let mut fn_raw: Vec<(FunId, (u32, u32))> = Vec::with_capacity(out.placements.len());
    for i in 0usize..out.placements.len() {
        let p = &out.placements[i];
        let seg_i = p.seg_idx as usize;
        if seg_i >= out.segments.len() || out.segments[seg_i].perm != SegPerm::RX {
            return Result::Err(ImageBuildErr::AddressMapInvalid);
        }
        if p.code_off > (u32::MAX as u64) {
            return Result::Err(ImageBuildErr::IndexOverflow);
        }
        fn_raw.push((p.fid, (p.seg_idx, u32::narrow(p.code_off))));
    }
    for i in 0usize..out.symbols.len() {
        let s = &out.symbols[i];
        if s.defined && s.is_code {
            match s.fun_id {
                Option::Some(fid) => {
                    let seg_i = s.seg_idx as usize;
                    if seg_i >= out.segments.len() || out.segments[seg_i].perm != SegPerm::RX {
                        return Result::Err(ImageBuildErr::AddressMapInvalid);
                    }
                    if s.off > (u32::MAX as u64) {
                        return Result::Err(ImageBuildErr::IndexOverflow);
                    }
                    fn_raw.push((fid, (s.seg_idx, u32::narrow(s.off))));
                }
                Option::None => {}
            }
        }
    }
    for i in 1usize..fn_raw.len() {
        let mut k = i;
        while k > 0usize && fn_raw[k - 1usize].0.0 > fn_raw[k].0.0
            decreases k
        {
            fn_raw.swap(k - 1usize, k);
            k -= 1usize;
        }
    }
    let mut fn_dedup: Vec<(FunId, (u32, u32))> = Vec::with_capacity(fn_raw.len());
    for i in 0usize..fn_raw.len() {
        if fn_dedup.len() > 0usize && fn_dedup[fn_dedup.len() - 1usize].0.0 == fn_raw[i].0.0 {
            if fn_dedup[fn_dedup.len() - 1usize].1 != fn_raw[i].1 {
                return Result::Err(ImageBuildErr::AddressMapInvalid);
            }
        } else {
            fn_dedup.push(fn_raw[i]);
        }
    }
    let fn_addrs = Tree::from_sorted(fn_dedup);

    Result::Ok(DataCheckInput {
        image,
        fixup_map,
        layouts,
        num_tys: u32::narrow(num_tys_u),
        ro_addrs,
        fn_addrs,
        consts,
    })
}

/// Quotes `out` directly into a closed kernel literal `TermId` of type `tcb::spec::obj::image::Image`
/// so `tl-replay --check-exe FILE` checks `tcb::spec::obj::image::image(file_bytes) == Some(img)`
/// against the shipped executable on disk.
pub fn quote_tcb_image_literal<B: Build>(
    b: &mut B,
    out: &LinkedOutput,
) -> (r: Result<TermId, ImageBuildErr>) with B::E + Alloc
    requires linked_output_valid(out)
    ensures match r {
        Result::Ok(tid) => b.valid_term(tid),
        Result::Err(_) => true,
    }
{
    if out.segments.len() == 0usize || out.requested_stack == 0u64 {
        return Result::Err(ImageBuildErr::InvalidLinkedOutput);
    }

    let arch_t = match out.arch {
        ObjArch::A64 => quote_const(b, &["Tcb", "Spec", "Obj", "ObjArch", "A64"]),
        ObjArch::X64 => quote_const(b, &["Tcb", "Spec", "Obj", "ObjArch", "X64"]),
    };
    let os_t = match out.os {
        ObjOs::Linux => quote_const(b, &["Tcb", "Spec", "Obj", "ObjOs", "Linux"]),
        ObjOs::MacOs => quote_const(b, &["Tcb", "Spec", "Obj", "ObjOs", "MacOs"]),
    };

    // Quote `segments: Seq<Segment>` with each segment zero-extended to `mem_size`.
    let seg_ty = quote_const(b, &["Tcb", "Spec", "Obj", "Segment"]);
    let mut seg_terms: Vec<TermId> = Vec::with_capacity(out.segments.len());
    for i in 0usize..out.segments.len() {
        let s = &out.segments[i];
        let st = quote_tcb_segment(b, s.vaddr, s.mem_size, s.bytes.as_slice(), s.perm)?;
        seg_terms.push(st);
    }
    let segs_list = quote_list(b, seg_ty, seg_terms.as_slice());

    let entry_t = quote_u64(b, out.entry_vaddr);
    let stack_t = b.nat_lit(out.requested_stack);

    // Quote `fixups: Seq<Fixup>`.
    let fx_ty = quote_const(b, &["Tcb", "Spec", "Obj", "Fixup"]);
    let mut fx_terms: Vec<TermId> = Vec::with_capacity(out.fixups.len());
    for i in 0usize..out.fixups.len() {
        let fxt = match out.fixups[i] {
            LinkedFixup::Rebase64 { seg_idx: _, off: _, vaddr, target_vaddr } => {
                let mk = quote_const(b, &["Tcb", "Spec", "Obj", "Fixup", "Rebase64"]);
                let va_t = quote_u64(b, vaddr);
                let tgt_t = quote_u64(b, target_vaddr);
                let add_t = quote_u64(b, 0u64);
                b.app_many(mk, &[va_t, tgt_t, add_t])
            }
            LinkedFixup::Bind64 { seg_idx: _, off: _, vaddr, sym, ext: _ } => {
                let mk = quote_const(b, &["Tcb", "Spec", "Obj", "Fixup", "Bind64"]);
                let va_t = quote_u64(b, vaddr);
                let sym_mk = quote_const(b, &["Tcb", "Spec", "Obj", "SymId", "mk"]);
                let sym_raw = quote_u32(b, sym.0);
                let sym_t = b.app(sym_mk, sym_raw);
                let add_t = quote_int_nonneg(b, 0u64);
                b.app_many(mk, &[va_t, sym_t, add_t])
            }
        };
        fx_terms.push(fxt);
    }
    let fixups_list = quote_list(b, fx_ty, fx_terms.as_slice());

    // Quote `symbols: Seq<Symbol>`.
    let u8_ty = quote_const(b, &["UInt8"]);
    let sym_ty = quote_const(b, &["Tcb", "Spec", "Obj", "Symbol"]);
    let sym_id_mk = quote_const(b, &["Tcb", "Spec", "Obj", "SymId", "mk"]);
    let sym_mk = quote_const(b, &["Tcb", "Spec", "Obj", "Symbol", "mk"]);
    let mut sym_terms: Vec<TermId> = Vec::with_capacity(out.symbols.len());
    for i in 0usize..out.symbols.len() {
        let s = &out.symbols[i];
        let sid_raw = quote_u32(b, s.id.0);
        let sid_t = b.app(sym_id_mk, sid_raw);
        let name_bs = s.name.as_bytes();
        let mut name_terms: Vec<TermId> = Vec::with_capacity(name_bs.len());
        for bi in 0usize..name_bs.len() {
            name_terms.push(quote_u8(b, name_bs[bi]));
        }
        let name_list = quote_list(b, u8_ty, name_terms.as_slice());
        let va_t = quote_u64(b, s.vaddr);
        let sz_t = quote_u64(b, s.size);
        let def_t = quote_bool(b, s.defined);
        sym_terms.push(b.app_many(sym_mk, &[sid_t, name_list, va_t, sz_t, def_t]));
    }
    let syms_list = quote_list(b, sym_ty, sym_terms.as_slice());

    let img_mk = quote_const(b, &["Tcb", "Spec", "Obj", "Image", "mk"]);
    Result::Ok(b.app_many(
        img_mk,
        &[arch_t, os_t, segs_list, entry_t, stack_t, fixups_list, syms_list],
    ))
}

/// Quotes `img: &ImageX` into a closed kernel literal `TermId` of type `pcb::layout::isa::Image`.
pub fn quote_pcb_image_literal<B: Build>(
    b: &mut B,
    img: &ImageX,
) -> (r: Result<TermId, ImageBuildErr>) with B::E + Alloc
    requires tree_entries_sorted(img.syms.view())
    ensures match r {
        Result::Ok(tid) => b.valid_term(tid),
        Result::Err(_) => true,
    }
{
    if (img.num_segments as usize) != img.segments.len() {
        return Result::Err(ImageBuildErr::InvalidLinkedOutput);
    }

    let arch_t = match img.arch {
        ObjArchX::Aarch64 => quote_const(b, &["Pcb", "ObjArch", "Aarch64"]),
        ObjArchX::X86_64 => quote_const(b, &["Pcb", "ObjArch", "X86_64"]),
    };
    let os_t = match img.os {
        ObjOsX::Macos => quote_const(b, &["Pcb", "ObjOs", "Macos"]),
        ObjOsX::Linux => quote_const(b, &["Pcb", "ObjOs", "Linux"]),
    };

    // Quote `segments: Radix<Segment>` as a 16-way `Pcb.Radix` literal.
    let seg_ty = quote_const(b, &["Pcb", "Segment"]);
    let seg_slice = img.segments.as_slice();
    let mut seg_terms: Vec<TermId> = Vec::with_capacity(seg_slice.len());
    for i in 0usize..seg_slice.len() {
        seg_terms.push(quote_pcb_segment(b, &seg_slice[i]));
    }
    let segs_radix = quote_radix16(b, seg_ty, seg_terms.as_slice());
    let num_segs_t = b.nat_lit(img.num_segments as u64);

    // Quote `syms: Tree<SymId, Symbol>` as a balanced `Pcb.Tree` literal.
    let sym_id_ty = quote_const(b, &["Pcb", "SymId"]);
    let sym_ty = quote_const(b, &["Pcb", "Symbol"]);
    let sym_slice = img.syms.as_slice();
    let mut sym_pairs: Vec<(TermId, TermId)> = Vec::with_capacity(sym_slice.len());
    for i in 0usize..sym_slice.len() {
        let k_t = quote_pcb_sym_id(b, sym_slice[i].0);
        let v_t = quote_pcb_symbol(b, &sym_slice[i].1);
        sym_pairs.push((k_t, v_t));
    }
    let syms_tree = quote_balanced_tree(b, sym_id_ty, sym_ty, sym_pairs.as_slice());

    // Quote `fixups: Seq<Fixup>`.
    let fx_ty = quote_const(b, &["Pcb", "Fixup"]);
    let mut fx_terms: Vec<TermId> = Vec::with_capacity(img.fixups.len());
    for i in 0usize..img.fixups.len() {
        fx_terms.push(quote_pcb_fixup(b, img.fixups[i]));
    }
    let fixups_list = quote_list(b, fx_ty, fx_terms.as_slice());

    let entry_seg_t = b.nat_lit(img.entry_seg as u64);
    let entry_off_t = b.nat_lit(img.entry_off);
    let req_stack_t = b.nat_lit(img.requested_stack);

    let img_mk = quote_const(b, &["Pcb", "Image", "mk"]);
    Result::Ok(b.app_many(
        img_mk,
        &[
            arch_t,
            os_t,
            segs_radix,
            num_segs_t,
            syms_tree,
            fixups_list,
            entry_seg_t,
            entry_off_t,
            req_stack_t,
        ],
    ))
}

/// Assembles the complete `CheckExeBundle` (quoted TCB `Image`, quoted PCB `Image`, `link_check`
/// inputs, `data_check` inputs, and certified `FrameTableX`) from `out` and `layouts`.
pub fn build_check_exe_bundle<B: Build>(
    b: &mut B,
    out: &LinkedOutput,
    layouts: LayoutTableX,
) -> (r: Result<CheckExeBundle, ImageBuildErr>) with B::E + Alloc
    requires linked_output_valid(out)
    requires layout_entries_sorted(layouts.view())
    ensures match r {
        Result::Ok(bundle) => b.valid_term(bundle.quoted_tcb_image)
            && b.valid_term(bundle.quoted_pcb_image)
            && bundle.image_hash == out.image_hash
            && check_exe_bundle_coherent(&bundle),
        Result::Err(_) => true,
    }
{
    let exe_digest = blake3::hash(out.exe_bytes.as_slice());
    if ImageHash::from_digest(exe_digest) != out.image_hash {
        return Result::Err(ImageBuildErr::InvalidLinkedOutput);
    }

    let link_input = build_link_check_input(out)?;
    let data_input = build_data_check_input(out, layouts)?;
    let quoted_tcb_image = quote_tcb_image_literal(b, out)?;
    let quoted_pcb_image = quote_pcb_image_literal(b, &link_input.image)?;

    Result::Ok(CheckExeBundle {
        exe_digest,
        image_hash: out.image_hash.copy(),
        quoted_tcb_image,
        quoted_pcb_image,
        link_input,
        data_input,
        frames: out.frames.clone(),
        stack_need: out.stack_need,
        requested_stack: out.requested_stack,
    })
}

/// Admits the linked executable through the trusted door (`door::door::link`), binding all
/// per-function `certs` and `bundle.image_hash` into a kernel-checked `ProgCert`.
pub fn certify_linked_program(
    certs: &[Cert],
    bundle: &CheckExeBundle,
) -> (r: Result<ProgCert, CertErr>) with World + Alloc
    requires certs.len() > 0usize
    requires !bundle.image_hash.is_zero()
    requires check_exe_bundle_coherent(bundle)
    ensures match r {
        Result::Ok(prog) => prog.image() == bundle.image_hash,
        Result::Err(_) => true,
    }
{
    door_link(certs, bundle.image_hash.copy())
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every coherent `CheckExeBundle` targeting Linux carries zero load-time fixups.
pub law linux_check_exe_bundle_has_no_fixups(b: CheckExeBundle)
    requires check_exe_bundle_coherent(&b)
    requires b.link_input.image.os == ObjOsX::Linux
    ensures b.link_input.image.fixups.view().len() == 0
        && b.link_input.fixup_map.view().len() == 0
    by crush([check_exe_bundle_coherent]);
