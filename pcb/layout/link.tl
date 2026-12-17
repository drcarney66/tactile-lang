//! Ghost relocation, fixup, symbol-table, and code-placement checker (`link_check` and
//! `link_sound`) (`pcb::layout::link`).
//!
//! Binds the Lean kernel definitions from `pcb/lean/Link.lean`:
//! - `RelocKind`, `LinkReloc`, `TaggedReloc`, `FunPlacement`
//! - Masked-`Nat` A64/x86-64 relocation decoders and indexed fixup checkers
//! - `wf_image`, `check_one_reloc`, `check_all_relocs`, `check_one_placement`,
//!   `check_placements_sorted`, `link_check`
//! - `reloc_holds_at_slide`, `a64_adrp_lo12_slide_sound`, `pcrel_slide_sound`, `link_sound`.
//!
//! 100% ghost-only: zero executable items.

use crate::blk::syntax::{ExternId, Fun};
use crate::check::MachIface;
use crate::dialect::FunId;
use crate::layout::isa::{
    ByteMap, Fixup, Image, Isa, LayoutWitness, ObjArch, ObjOs, Segment, SymId,
};
use crate::layout::layout::layout_check;
use crate::radix::Radix;
use crate::tree::Tree;
use lang::ghost_num::{Int, Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Relocation kinds checked against a linked `Image` and its symbol table.
#[kernel("Pcb.RelocKind")]
pub ghost enum RelocKind {
    /// AArch64 26-bit PC-relative call/branch (`bl`/`b`).
    A64Call26,
    /// AArch64 `adrp` + `add` low-12 page-relative pair with byte delta to the `add` instruction.
    A64AdrpAddLo12(Nat),
    /// AArch64 `adrp` + `ldr` low-12 page-relative pair with `(delta_bytes, log2_scale)`.
    A64AdrpLdrLo12(Nat, Nat),
    /// x86-64 32-bit PC-relative displacement.
    X64Pc32,
    /// x86-64 32-bit PLT/call PC-relative displacement.
    X64Plt32,
    /// 64-bit absolute pointer slot (backed by a chained fixup on macOS).
    Abs64,
}

/// One relocation record in a linked image:
/// `seg_idx` and `off` locate the instruction/pointer in `img.segments`;
/// `target` names the `Symbol` in `img.syms`, with byte `addend`.
#[kernel("Pcb.LinkReloc")]
pub ghost struct LinkReloc {
    /// Segment index containing the relocated instruction or data slot.
    pub seg_idx: Nat,
    /// Byte offset inside `seg_idx`.
    pub off: Nat,
    /// Relocation encoding kind.
    pub kind: RelocKind,
    /// Referenced symbol identifier in `img.syms`.
    pub target: SymId,
    /// Byte addend applied to the target symbol address.
    pub addend: Nat,
}

/// Optional fixup-table index accompanying an `Abs64` relocation on macOS
/// (`Option::None` for static `slide == 0`).
#[kernel("Pcb.TaggedReloc")]
pub ghost struct TaggedReloc {
    /// Underlying relocation record.
    pub reloc: LinkReloc,
    /// Optional index into `img.fixups` / `fixup_map` for macOS chained fixups.
    pub fixup_idx: Option<Nat>,
}

/// Placement of one certified function's relocatable object slice inside a linked `Image`.
#[kernel("Pcb.FunPlacement")]
pub ghost struct FunPlacement {
    /// Certified function identifier.
    pub fid: FunId,
    /// Symbol-table identifier exported or defined for this function.
    pub sym_id: SymId,
    /// Executable segment index in `img.segments`.
    pub seg_idx: Nat,
    /// Starting byte offset of the function's code slice within `seg_idx`.
    pub code_off: Nat,
    /// Byte length of the function's code slice.
    pub code_len: Nat,
}

/// Sign-extend a `bits`-wide unsigned `Nat` (`raw < 2^bits`) to `Int`.
#[kernel("Pcb.signExtendNat")]
pub ghost fn sign_extend_nat(bits: Nat, raw: Nat) -> Int;

/// Resolve the static virtual address (`slide == 0`) of a defined `Symbol` plus `addend`.
#[kernel("Pcb.resolveDefinedSymVaddr")]
pub ghost fn resolve_defined_sym_vaddr(img: &Image, sym_id: SymId, addend: Nat) -> Option<Nat>;

/// Decode an AArch64 `bl` (`0b100101`) or `b` (`0b000101`) 32-bit instruction word and
/// return its signed 26-bit byte displacement (`imm26 * 4`).
#[kernel("Pcb.decodeA64Branch26Disp")]
pub ghost fn decode_a64_branch26_disp(w32: Nat) -> Option<Int>;

/// Decode an AArch64 `adrp` 32-bit instruction word, returning `(rd, page_delta_bytes)`
/// where `rd < 31` and `page_delta_bytes = sign_extend_21(immhi:immlo) * 4096`.
#[kernel("Pcb.decodeA64Adrp")]
pub ghost fn decode_a64_adrp(w32: Nat) -> Option<(Nat, Int)>;

/// Decode an AArch64 64-bit `add Xd, Xn, #imm12` (`sh = 0`) word, returning `(rn, imm12)`.
#[kernel("Pcb.decodeA64AddLo12")]
pub ghost fn decode_a64_add_lo12(w32: Nat) -> Option<(Nat, Nat)>;

/// Decode an AArch64 unsigned-offset `ldr` word with log2 access size `scale <= 4`,
/// returning `(rn, imm12 * 2^scale)`.
#[kernel("Pcb.decodeA64LdrLo12")]
pub ghost fn decode_a64_ldr_lo12(scale: Nat, w32: Nat) -> Option<(Nat, Nat)>;

/// Check whether `fixup_map` at `fixup_idx < num_fixups` holds the exact `Fixup::Rebase64` entry.
#[kernel("Pcb.checkIndexedFixupRebase")]
pub ghost fn check_indexed_fixup_rebase(
    num_fixups: Nat,
    fixup_map: Radix<Fixup>,
    fixup_idx: Nat,
    seg_idx: Nat,
    off: Nat,
    target_vaddr: Nat,
) -> bool;

/// Check whether `fixup_map` at `fixup_idx < num_fixups` holds the exact `Fixup::Bind64` entry.
#[kernel("Pcb.checkIndexedFixupBind")]
pub ghost fn check_indexed_fixup_bind(
    num_fixups: Nat,
    fixup_map: Radix<Fixup>,
    fixup_idx: Nat,
    seg_idx: Nat,
    off: Nat,
    ext: ExternId,
) -> bool;

/// Check one segment's internal bounds and 4 KiB / 16 KiB page alignment.
#[kernel("Pcb.checkSegmentWf")]
pub ghost fn check_segment_wf(os: ObjOs, arch: ObjArch, seg: Segment) -> bool;

/// Check that segments `idx ..< idx + rem` are present, well-formed, and strictly increasing /
/// non-overlapping in virtual address order (`prev_end <= seg.vaddr`).
#[kernel("Pcb.checkSegmentsOrdered")]
pub ghost fn check_segments_ordered(
    os: ObjOs,
    arch: ObjArch,
    segs: Radix<Segment>,
    idx: Nat,
    rem: Nat,
    prev_end: Nat,
) -> bool;

/// Check that every `Fixup` targets an 8-byte-aligned slot inside a writable `RW` segment
/// and agrees with `fixup_map` at sequential index `idx`.
#[kernel("Pcb.checkFixupsWf")]
pub ghost fn check_fixups_wf(
    segs: Radix<Segment>,
    fixup_map: Radix<Fixup>,
    idx: Nat,
    fixups: Seq<Fixup>,
) -> bool;

/// Image well-formedness checker: verifies non-overlapping page-aligned
/// segments, `RX` entry point, writable-only fixups, and Linux static `ET_EXEC` zero-fixup
/// enforcement.
#[kernel("Pcb.wfImage")]
pub ghost fn wf_image(img: &Image, fixup_map: Radix<Fixup>) -> bool;

/// Verify one relocation record against `img` and `fixup_map`.
#[kernel("Pcb.checkOneReloc")]
pub ghost fn check_one_reloc(img: &Image, fixup_map: Radix<Fixup>, tr: TaggedReloc) -> bool;

/// Verify all relocation records sequentially.
#[kernel("Pcb.checkAllRelocs")]
pub ghost fn check_all_relocs(
    img: &Image,
    fixup_map: Radix<Fixup>,
    relocs: Seq<TaggedReloc>,
) -> bool;

/// Verify one certified function placement against `img.syms`, `img.segments`, and its
/// relocatable object slice bytes.
#[kernel("Pcb.checkOnePlacement")]
pub ghost fn check_one_placement(
    img: &Image,
    obj_slices: Tree<FunId, ByteMap>,
    fp: FunPlacement,
) -> bool;

/// Check that placements are sorted strictly by `FunId` (guaranteeing `FunId`
/// collision-freedom) and every placement passes `check_one_placement`.
#[kernel("Pcb.checkPlacementsSorted")]
pub ghost fn check_placements_sorted(
    img: &Image,
    obj_slices: Tree<FunId, ByteMap>,
    prev_opt: Option<FunId>,
    placements: Seq<FunPlacement>,
) -> bool;

/// Linear kernel relocation, fixup, and placement checker:
/// verifies `wf_image`, every relocation and fixup kind against the symbol table, `FunId`
/// collision-freedom across all certified placements, and byte-exact code-slice embedding.
#[kernel("Pcb.link_check")]
pub ghost fn link_check(
    img: &Image,
    fixup_map: Radix<Fixup>,
    relocs: Seq<TaggedReloc>,
    obj_slices: Tree<FunId, ByteMap>,
    placements: Seq<FunPlacement>,
) -> bool;

/// Semantic meaning of a verified relocation in `img` at any page-aligned loader `slide`
/// (`slide % 4096 == 0`, and `slide == 0` on Linux static `ET_EXEC`).
#[kernel("Pcb.RelocHoldsAtSlide")]
pub ghost fn reloc_holds_at_slide(
    img: &Image,
    fixup_map: Radix<Fixup>,
    tr: TaggedReloc,
    slide: Nat,
) -> Prop;

/// A64 `adrp` + `add`/`ldr` PIC slide-invariance lemma:
/// for every 4 KiB page-aligned loader slide, adding `page_delta_bytes` to the slid PC's
/// 4 KiB page base and adding the 12-bit page offset reconstructs `target_addr + slide`.
#[kernel("Pcb.a64_adrp_lo12_slide_sound")]
pub law a64_adrp_lo12_slide_sound(
    site_addr: Nat,
    target_addr: Nat,
    lo_off_val: Nat,
    slide: Nat,
    page_delta_bytes: Int,
)
    requires (((site_addr / 4096) * 4096) as Int) + page_delta_bytes
        == (((target_addr / 4096) * 4096) as Int)
    requires lo_off_val == target_addr % 4096
    requires slide % 4096 == 0
    ensures ((((site_addr + slide) / 4096) * 4096) as Int)
        + page_delta_bytes
        + (lo_off_val as Int)
        == ((target_addr + slide) as Int);

/// PC-relative (`A64Call26`, `X64Pc32`, `X64Plt32`) slide-invariance lemma.
#[kernel("Pcb.pcrel_slide_sound")]
pub law pcrel_slide_sound(anchor_addr: Nat, target_addr: Nat, slide: Nat, disp_bytes: Int)
    requires (anchor_addr as Int) + disp_bytes == (target_addr as Int)
    ensures ((anchor_addr + slide) as Int) + disp_bytes == ((target_addr + slide) as Int);

/// Soundness of `link_check`:
/// establishes `wf_image`, Linux zero-fixup and macOS `RW`-only fixups, PIC slide-invariant
/// relocation resolution (`reloc_holds_at_slide`), pairwise-distinct `FunId` placements, and
/// `code_run_add` transport of per-function `layout_check` into the linked `Image`.
#[kernel("Pcb.link_sound")]
pub law link_sound<I: Isa>(
    img: &Image,
    fixup_map: Radix<Fixup>,
    relocs: Seq<TaggedReloc>,
    obj_slices: Tree<FunId, ByteMap>,
    placements: Seq<FunPlacement>,
)
    requires link_check(img, fixup_map, relocs, obj_slices, placements)
    ensures wf_image(img, fixup_map)
    ensures img.os == ObjOs::Linux ==> img.fixups.len() == 0
    ensures forall i: Nat, slide: Nat {
        i < relocs.len()
            && slide % 4096 == 0
            && (img.os == ObjOs::Linux ==> slide == 0)
            ==> reloc_holds_at_slide(img, fixup_map, relocs.index_at(i), slide)
    }
    ensures forall i: Nat, j: Nat, a: FunPlacement, b: FunPlacement {
        i < j
            && placements.get(i) == Option::Some(a)
            && placements.get(j) == Option::Some(b)
            ==> a.fid != b.fid
    }
    ensures forall i: Nat, phys_fun: Fun<I::Phys>,
        obj_img: Image, w: LayoutWitness, callees: Tree<FunId, MachIface> {
        i < placements.len()
            && w.code_off == 0
            && w.code_len == placements.index_at(i).code_len
            && (forall obj_seg: Segment {
                obj_img.segments.get(w.seg_idx) == Option::Some(obj_seg)
                    ==> obj_slices.get(placements.index_at(i).fid) == Option::Some(obj_seg.bytes)
            })
            && layout_check::<I>(&phys_fun, &obj_img, &w, &callees)
            ==> layout_check::<I>(
                &phys_fun,
                img,
                &w.relocate(placements.index_at(i).seg_idx, placements.index_at(i).code_off),
                &callees,
            )
    };
