//! Ghost constant data layout table (`LayoutTable`), well-formedness (`wf_layout`),
//! Core literal byte representation (`core_val_repr`), and read-only constant checker
//! (`data_check` and `data_sound`) (`pcb::layout::data`).
//!
//! Binds the Lean kernel definitions from `pcb/lean/Data.lean`.
//!
//! 100% ghost-only: zero executable items.

use crate::corelang::types::TyIx;
use crate::corelang::val::{Val, ValRadix, W};
use crate::dialect::FunId;
use crate::layout::isa::{ByteMap, Fixup, Image, ObjOs, Segment, SymId};
use crate::layout::link::check_fixups_wf;
use crate::radix::Radix;
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Exact byte width (`1`, `2`, `4`, or `8`) of a Core machine word width `W`.
#[kernel("Pcb.W.byteSize")]
pub ghost fn word_byte_size(w: W) -> Nat;

/// Every Core word width has a strictly positive byte size.
#[kernel("Pcb.W.byteSize_pos")]
pub law word_byte_size_pos(w: W)
    ensures 0 < word_byte_size(w);

/// Read an unsigned little-endian word of width `w` from `ByteMap` at `off` as a masked `Nat`.
#[kernel("Pcb.readWordBytes")]
pub ghost fn read_word_bytes(m: ByteMap, off: Nat, w: W) -> Option<Nat>;

/// Every value returned by `read_word_bytes` is strictly less than `w.modulus()`.
#[kernel("Pcb.readWordBytes_lt_modulus")]
pub law read_word_bytes_lt_modulus(m: ByteMap, off: Nat, w: W, n: Nat)
    requires read_word_bytes(m, off, w) == Option::Some(n)
    ensures n < w.modulus();

/// Placement of logical field `field_ix` inside a `Struct` layout.
#[kernel("Pcb.FieldLayout")]
pub ghost struct FieldLayout {
    /// Zero-based logical field index in the source struct.
    pub field_ix: Nat,
    /// Byte offset of this field from the start of the struct.
    pub offset: Nat,
    /// Topological type index of the field in `LayoutTable`.
    pub ty: TyIx,
}

/// Invalid bit-pattern window `[invalid_lo, invalid_hi]` of width `width` at `offset`
/// used by niche-encoded enum variants.
#[kernel("Pcb.NicheSpec")]
pub ghost struct NicheSpec {
    /// Byte offset of the niche word within the enum representation.
    pub offset: Nat,
    /// Bit width of the niche word.
    pub width: W,
    /// Inclusive lower bound of invalid payload bit patterns used as niche tags.
    pub invalid_lo: Nat,
    /// Inclusive upper bound of invalid payload bit patterns used as niche tags.
    pub invalid_hi: Nat,
}

/// Placement of one enum variant inside an `Enum` layout.
#[kernel("Pcb.VariantLayout")]
pub ghost struct VariantLayout {
    /// Encoded discriminant value stored in the tag or niche slot.
    pub discr: Nat,
    /// Optional payload type index in `LayoutTable`.
    pub payload: Option<TyIx>,
    /// Byte offset of the variant payload within the enum representation.
    pub payload_off: Nat,
    /// Whether this variant is distinguished by a niche value rather than an explicit tag word.
    pub uses_niche: bool,
}

/// Unnested representation kind of one `DataLayout` entry (`numNested == 0`:
/// all child type references go through topological `TyIx` indices).
#[kernel("Pcb.DataKind")]
pub ghost enum DataKind {
    /// Zero-sized unit type `()`.
    Unit,
    /// 1-byte boolean (`0` or `1`).
    Bool,
    /// 4-byte Unicode scalar value (`char`).
    Char,
    /// Little-endian machine word of width `W`.
    Word(W),
    /// 64-bit raw or reference pointer.
    Ptr,
    /// 64-bit function pointer.
    FnPtr,
    /// Fixed-length homogeneous array `(elem_ty, count, stride)`.
    Array(TyIx, Nat, Nat),
    /// Fat slice pair `(elem_ty, stride)` encoded as `(ptr, len)`.
    Slice(TyIx, Nat),
    /// Product layout with explicit field offsets.
    Struct(Seq<FieldLayout>),
    /// Tagged or niche-optimized sum `(tag_width, tag_off, niche, variants)`.
    Enum(Option<W>, Nat, Option<NicheSpec>, Tree<Nat, VariantLayout>),
}

/// Byte size, alignment, and internal layout of one type in `LayoutTable`.
#[kernel("Pcb.DataLayout")]
pub ghost struct DataLayout {
    /// Total byte size (multiple of `align`).
    pub size: Nat,
    /// Power-of-two byte alignment (`align > 0`).
    pub align: Nat,
    /// Unnested representation kind.
    pub kind: DataKind,
}

/// Balanced-tree `LayoutTable` emitted as a literal by the compiler.
#[kernel("Pcb.LayoutTable")]
pub ghost type LayoutTable = Tree<TyIx, DataLayout>;

/// One constant literal entry in a linked `Image` checked by `data_check`.
#[kernel("Pcb.ConstEntry")]
pub ghost struct ConstEntry {
    /// Symbol-table identifier naming this constant in `img.syms`.
    pub sym_id: SymId,
    /// Segment index holding the constant's bytes.
    pub seg_idx: Nat,
    /// Byte offset inside `seg_idx`.
    pub off: Nat,
    /// Type index of the constant in `LayoutTable`.
    pub ty: TyIx,
    /// Core constant value represented by the segment bytes.
    pub val: Val,
    /// Whether this constant must live in a non-writable (`R`) segment.
    pub require_read_only: bool,
    /// Optional index into `fixup_map` when the constant encodes a pointer.
    pub ptr_fixup_idx: Option<Nat>,
}

/// Power-of-two test on `Nat` using bitwise `&`: `n > 0 && (n & (n - 1)) == 0`.
#[kernel("Pcb.isPow2Nat")]
pub ghost fn is_pow2_nat(n: Nat) -> bool;

/// Any `n` passing `is_pow2_nat` is strictly positive.
#[kernel("Pcb.isPow2Nat_pos")]
pub law is_pow2_nat_pos(n: Nat)
    requires is_pow2_nat(n)
    ensures 0 < n;

/// Byte-interval disjointness `[o1, o1 + s1) ∩ [o2, o2 + s2) = empty`.
#[kernel("Pcb.byteRangesDisjoint")]
pub ghost fn byte_ranges_disjoint(o1: Nat, s1: Nat, o2: Nat, s2: Nat) -> bool;

/// Validate one `(ty, dl)` entry of `LayoutTable`.
#[kernel("Pcb.wfLayoutEntry")]
pub ghost fn wf_layout_entry(layouts: LayoutTable, num_tys: Nat, ty: TyIx, dl: DataLayout) -> bool;

/// Kernel-evaluated well-formedness check over `LayoutTable` with topological bound `num_tys`.
#[kernel("Pcb.wf_layout")]
pub ghost fn wf_layout(layouts: LayoutTable, num_tys: Nat) -> bool;

/// Pointwise extraction of `wf_layout_entry` from `wf_layout`.
#[kernel("Pcb.wf_layout_get")]
pub law wf_layout_get(layouts: LayoutTable, num_tys: Nat, ty: TyIx, dl: DataLayout)
    requires wf_layout(layouts, num_tys)
    requires layouts.get_nat(ty) == Option::Some(dl)
    ensures wf_layout_entry(layouts, num_tys, ty, dl);

/// Every entry of a well-formed `LayoutTable` has positive alignment dividing its size.
#[kernel("Pcb.wf_layout_align_pos")]
pub law wf_layout_align_pos(layouts: LayoutTable, num_tys: Nat, ty: TyIx, dl: DataLayout)
    requires wf_layout(layouts, num_tys)
    requires layouts.get_nat(ty) == Option::Some(dl)
    ensures 0 < dl.align && dl.size % dl.align == 0;

/// Check that every `(vaddr, (b_seg_idx, b_off))` in `ro_addrs` names an immutable
/// read-only (`R` or `RX`) segment location in `img` with `b_seg.vaddr + b_off == vaddr`.
#[kernel("Pcb.wfRoAddrs")]
pub ghost fn wf_ro_addrs(img: Image, ro_addrs: Tree<Nat, (Nat, Nat)>) -> bool;

/// Check that every `(fid, (c_seg_idx, c_off))` in `fn_addrs` names an in-bounds code
/// address in an `RX` segment of `img`.
#[kernel("Pcb.wfFnAddrs")]
pub ghost fn wf_fn_addrs(img: Image, fn_addrs: Tree<FunId, (Nat, Nat)>) -> bool;

/// Check whether a 64-bit pointer slot at `(seg, seg_idx, off)` resolves to
/// `target_vaddr + slide` at runtime (static on Linux, `Fixup::Rebase64` on macOS).
#[kernel("Pcb.checkRelocatedPtr64")]
pub ghost fn check_relocated_ptr64(
    img: Image,
    fixup_map: Radix<Fixup>,
    seg: Segment,
    seg_idx: Nat,
    off: Nat,
    target_vaddr: Nat,
    ptr_fixup_idx: Option<Nat>,
) -> bool;

/// Semantic meaning of a 64-bit pointer slot at `(seg, seg_idx, off)` at loader `slide`.
#[kernel("Pcb.PtrSlotResolvesAtSlide")]
pub ghost fn ptr_slot_resolves_at_slide(
    img: Image,
    fixup_map: Radix<Fixup>,
    seg: Segment,
    seg_idx: Nat,
    off: Nat,
    target_vaddr: Nat,
    slide: Nat,
) -> Prop;

/// Soundness of `check_relocated_ptr64` at any valid loader `slide`.
#[kernel("Pcb.checkRelocatedPtr64_sound")]
pub law check_relocated_ptr64_sound(
    img: Image,
    fixup_map: Radix<Fixup>,
    seg: Segment,
    seg_idx: Nat,
    off: Nat,
    target_vaddr: Nat,
    slide: Nat,
    ptr_fixup_idx: Option<Nat>,
)
    requires check_fixups_wf(img.segments, fixup_map, 0, img.fixups)
    requires img.os == ObjOs::Linux ==> slide == 0
    requires check_relocated_ptr64(img, fixup_map, seg, seg_idx, off, target_vaddr, ptr_fixup_idx)
    ensures ptr_slot_resolves_at_slide(img, fixup_map, seg, seg_idx, off, target_vaddr, slide);

/// Valid Unicode scalar test for `DataKind::Char` (`c <= 0x10FFFF` and not a UTF-16 surrogate).
#[kernel("Pcb.isUnicodeScalarNat")]
pub ghost fn is_unicode_scalar_nat(c: Nat) -> bool;

/// Structural value-to-bytes representation relation (`Repr` for Core `Val` constants)
/// over `LayoutTable` with topological bound `bound`,
/// relating Core literal `v` of type `ty` to `[off, off + dl.size)` in `seg.bytes` at `slide`.
#[kernel("Pcb.CoreValRepr")]
pub ghost fn core_val_repr(
    img: Image,
    fixup_map: Radix<Fixup>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    layouts: LayoutTable,
    slide: Nat,
    bound: Nat,
    ty: TyIx,
    v: Val,
    seg: Segment,
    seg_idx: Nat,
    off: Nat,
) -> Prop;

/// Kernel-evaluated byte comparison against `Val` literal under `LayoutTable`.
#[kernel("Pcb.checkValBytes")]
pub ghost fn check_val_bytes(
    img: Image,
    fixup_map: Radix<Fixup>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    layouts: LayoutTable,
    bound: Nat,
    ty: TyIx,
    v: Val,
    seg: Segment,
    seg_idx: Nat,
    off: Nat,
    ptr_fixup_idx: Option<Nat>,
) -> bool;

/// Check `rem` contiguous array or slice elements starting at element index `idx`.
#[kernel("Pcb.checkArrayElemsBytes")]
pub ghost fn check_array_elems_bytes(
    img: Image,
    fixup_map: Radix<Fixup>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    layouts: LayoutTable,
    bound: Nat,
    elem_ty: TyIx,
    elems: ValRadix,
    seg: Segment,
    seg_idx: Nat,
    base_off: Nat,
    stride: Nat,
    idx: Nat,
    rem: Nat,
) -> bool;

/// Check every field in a `Struct` layout sequentially against `field_vals`.
#[kernel("Pcb.checkStructFieldsBytes")]
pub ghost fn check_struct_fields_bytes(
    img: Image,
    fixup_map: Radix<Fixup>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    layouts: LayoutTable,
    bound: Nat,
    field_vals: ValRadix,
    seg: Segment,
    seg_idx: Nat,
    base_off: Nat,
    fields: Seq<FieldLayout>,
) -> bool;

/// Soundness of `check_val_bytes`: a passing byte check establishes `core_val_repr`
/// at every valid loader `slide`.
#[kernel("Pcb.checkValBytes_sound")]
pub law check_val_bytes_sound(
    img: Image,
    fixup_map: Radix<Fixup>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    layouts: LayoutTable,
    bound: Nat,
    ty: TyIx,
    v: Val,
    seg: Segment,
    seg_idx: Nat,
    off: Nat,
    ptr_fixup_idx: Option<Nat>,
    slide: Nat,
)
    requires check_fixups_wf(img.segments, fixup_map, 0, img.fixups)
    requires check_val_bytes(
        img,
        fixup_map,
        ro_addrs,
        fn_addrs,
        layouts,
        bound,
        ty,
        v,
        seg,
        seg_idx,
        off,
        ptr_fixup_idx,
    )
    requires img.os == ObjOs::Linux ==> slide == 0
    ensures core_val_repr(
        img,
        fixup_map,
        ro_addrs,
        fn_addrs,
        layouts,
        slide,
        bound,
        ty,
        v,
        seg,
        seg_idx,
        off,
    );

/// Check one `ConstEntry` against `img`, `fixup_map`, `layouts`, `ro_addrs`, and `fn_addrs`.
#[kernel("Pcb.checkOneConst")]
pub ghost fn check_one_const(
    img: Image,
    fixup_map: Radix<Fixup>,
    layouts: LayoutTable,
    num_tys: Nat,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    c: ConstEntry,
) -> bool;

/// Check all constants in `consts` sequentially.
#[kernel("Pcb.checkAllConsts")]
pub ghost fn check_all_consts(
    img: Image,
    fixup_map: Radix<Fixup>,
    layouts: LayoutTable,
    num_tys: Nat,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    consts: Seq<ConstEntry>,
) -> bool;

/// Kernel-evaluated constant data checker:
/// validates `wf_layout`, `check_fixups_wf`, `wf_ro_addrs`, `wf_fn_addrs`, and every
/// constant's symbol metadata, permissions, alignment, bounds, and `core_val_repr`.
#[kernel("Pcb.data_check")]
pub ghost fn data_check(
    img: Image,
    fixup_map: Radix<Fixup>,
    layouts: LayoutTable,
    num_tys: Nat,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    consts: Seq<ConstEntry>,
) -> bool;

/// Soundness of `data_check`:
/// establishes `wf_layout`, immutable read-only backing addresses, and for every constant
/// `c` in `consts` at every valid `slide`, symbol/segment/layout agreement, alignment
/// preservation, bounds, and `core_val_repr`.
#[kernel("Pcb.data_sound")]
pub law data_sound(
    img: Image,
    fixup_map: Radix<Fixup>,
    layouts: LayoutTable,
    num_tys: Nat,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    consts: Seq<ConstEntry>,
)
    requires data_check(img, fixup_map, layouts, num_tys, ro_addrs, fn_addrs, consts)
    ensures wf_layout(layouts, num_tys)
    ensures forall vaddr: Nat, pair: (Nat, Nat) {
        ro_addrs.get_nat(vaddr) == Option::Some(pair)
            ==> exists b_seg: Segment {
                img.segments.get(pair.0) == Option::Some(b_seg)
                    && b_seg.perm.is_writable() == false
                    && pair.1 <= b_seg.filesz
                    && b_seg.filesz <= b_seg.memsz
                    && b_seg.vaddr + pair.1 == vaddr
            }
    }
    ensures forall i: Nat, c: ConstEntry, slide: Nat {
        i < consts.len()
            && consts.index_at(i) == c
            && (img.os == ObjOs::Linux ==> slide == 0)
            ==> exists sym: crate::layout::isa::Symbol, seg: Segment, dl: DataLayout {
                img.syms.get(c.sym_id) == Option::Some(sym)
                    && sym.defined
                    && sym.is_code == false
                    && sym.seg_idx == c.seg_idx
                    && sym.off == c.off
                    && sym.size == dl.size
                    && img.segments.get(c.seg_idx) == Option::Some(seg)
                    && layouts.get_nat(c.ty) == Option::Some(dl)
                    && (c.require_read_only ==> seg.perm.is_writable() == false)
                    && 0 < dl.align
                    && (seg.vaddr + c.off) % dl.align == 0
                    && (slide % dl.align == 0 ==> ((seg.vaddr + slide) + c.off) % dl.align == 0)
                    && c.off + dl.size <= seg.filesz
                    && seg.filesz <= seg.memsz
                    && core_val_repr(
                        img,
                        fixup_map,
                        ro_addrs,
                        fn_addrs,
                        layouts,
                        slide,
                        num_tys,
                        c.ty,
                        c.val,
                        seg,
                        c.seg_idx,
                        c.off,
                    )
            }
    };
