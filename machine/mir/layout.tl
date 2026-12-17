//! Untrusted natural type-layout producer (`machine/mir/layout.tl`).
//!
//! Computes natural packed layouts honoring struct field reordering, enum niche optimization
//! (`bool`, `char`, and nested struct fields carrying them), `#[repr(C)]`, `#[repr(u8)]`, and
//! `#[repr(align(N))]`, and emits executable mirrors quoting directly to a balanced
//! `tcb::spec::abi::layout_wf::LayoutTable` literal validated in the kernel by `wf_layout`.

use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use tactics_api::attrs::simp;
pub use tcb::spec::abi::layout_wf::{
    FieldLayout, LayoutId, LayoutTable, NicheSpec, ReprAttr, ScalarKind, TypeLayout,
    TypeLayoutKind, VariantLayout, align_up_nat, is_pow2_u64, layout_get, repr_align_floor,
    scalar_has_niche, scalar_size_align, wf_layout,
};

// ============================================================================
// 1. Executable Layout Mirrors (`#[quote_of(tcb::spec::abi::layout_wf::..)]`)
// ============================================================================

/// Executable mirror of `tcb::spec::abi::layout_wf::FieldLayout`.
#[derive(Copy, Clone, Eq, Hash, Quote)]
#[quote_of(tcb::spec::abi::layout_wf::FieldLayout)]
pub struct FieldLayoutX {
    /// Zero-based logical source field ordinal.
    pub field_ix: u32,
    /// Byte offset from the start of the enclosing struct (aligned to the field's alignment).
    pub offset: u64,
    /// Topological child `LayoutId` (`ty < parent_id`).
    pub ty: u32,
}

/// Executable mirror of `tcb::spec::abi::layout_wf::NicheSpec`.
#[derive(Copy, Clone, Eq, Hash, Quote)]
#[quote_of(tcb::spec::abi::layout_wf::NicheSpec)]
pub struct NicheSpecX {
    /// Byte offset of the uninhabited scalar window from the start of the enclosing type.
    pub offset: u64,
    /// Width in bytes (`1` for `bool`, `4` for `char`).
    pub width: u8,
    /// Inclusive lower bound of the uninhabited bit-pattern window.
    pub invalid_lo: u64,
    /// Inclusive upper bound of the uninhabited bit-pattern window.
    pub invalid_hi: u64,
}

impl NicheSpecX {
    /// Number of distinct uninhabited niche bit patterns available in `[invalid_lo, invalid_hi]`.
    pub open(pub) fn capacity(self) -> (cap: u64)
        requires self.invalid_lo <= self.invalid_hi
            && (self.invalid_hi - self.invalid_lo) < u64::MAX
        ensures (cap as Nat) == (self.invalid_hi as Nat) - (self.invalid_lo as Nat) + 1
    {
        (self.invalid_hi - self.invalid_lo) + 1u64
    }

    /// Shifts this niche window forward by `delta` bytes when embedding into a parent struct or enum.
    pub open(pub) fn shift(self, delta: u64) -> (shifted: Option<NicheSpecX>)
        ensures match shifted {
            Option::Some(ns) => (ns.offset as Nat) == (self.offset as Nat) + (delta as Nat)
                && ns.width == self.width
                && ns.invalid_lo == self.invalid_lo
                && ns.invalid_hi == self.invalid_hi,
            Option::None => (self.offset as Nat) + (delta as Nat) > (u64::MAX as Nat),
        }
    {
        match self.offset.checked_add(delta) {
            Option::Some(off) => Option::Some(NicheSpecX {
                offset: off,
                width: self.width,
                invalid_lo: self.invalid_lo,
                invalid_hi: self.invalid_hi,
            }),
            Option::None => Option::None,
        }
    }
}

/// Executable mirror of `tcb::spec::abi::layout_wf::VariantLayout`.
#[derive(Copy, Clone, Eq, Hash, Quote)]
#[quote_of(tcb::spec::abi::layout_wf::VariantLayout)]
pub struct VariantLayoutX {
    /// Discriminant integer stored in the tag or niche window.
    pub discr: u64,
    /// Optional topological payload `LayoutId` (`Option::None` for unit variants).
    pub payload: Option<u32>,
    /// Byte offset of the payload inside the enum (`0` when `payload` is `None`).
    pub payload_offset: u64,
    /// Whether this unit variant is encoded via the enclosing enum's `NicheSpec`.
    pub uses_niche: bool,
}

/// Executable mirror of `tcb::spec::abi::layout_wf::TypeLayoutKind`.
#[derive(Clone, Eq, Quote)]
#[quote_of(tcb::spec::abi::layout_wf::TypeLayoutKind)]
pub enum TypeLayoutKindX {
    /// Primitive machine scalar layout (`Unit`, `Bool`, `U8`..`I64`, `Char`, `Ptr`).
    Scalar(ScalarKind),
    /// Fixed-length contiguous array `[Elem; count]` with element byte stride `stride`.
    Array { elem: u32, count: u64, stride: u64 },
    /// Frozen shared fat slice `&[Elem]` (`16` bytes: `(ptr, len)`).
    Slice { elem: u32 },
    /// Struct layout governed by `repr` (`Natural` reordering, `#[repr(C)]`, `#[repr(align(N))]`).
    Struct { repr: ReprAttr, fields: Vec<FieldLayoutX> },
    /// Enum layout governed by `repr` (`Natural` niche optimization, `#[repr(C)]`, `#[repr(u8)]`, `#[repr(align(N))]`).
    Enum {
        repr: ReprAttr,
        tag_offset: u64,
        tag_width: u8,
        niche: Option<NicheSpecX>,
        variants: Vec<VariantLayoutX>,
    },
}

impl Drop for TypeLayoutKindX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TypeLayoutKindX::Struct { repr: _, fields } => {
                let _ = fields;
            }
            TypeLayoutKindX::Enum {
                repr: _,
                tag_offset: _,
                tag_width: _,
                niche: _,
                variants,
            } => {
                let _ = variants;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `tcb::spec::abi::layout_wf::TypeLayout`.
#[derive(Clone, Eq, Quote)]
#[quote_of(tcb::spec::abi::layout_wf::TypeLayout)]
pub struct TypeLayoutX {
    /// Total byte size (always a multiple of `align`).
    pub size: u64,
    /// Power-of-two byte alignment (`align >= 1`).
    pub align: u64,
    /// Kind-specific internal layout.
    pub kind: TypeLayoutKindX,
}

impl Drop for TypeLayoutX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TypeLayoutX { size: _, align: _, kind } = self;
        let _ = kind;
    }
}

/// Ghost predicate asserting that `LayoutTableX` entries are strictly sorted in ascending `u32`
/// topological key order for balanced BST quoting to `tcb::spec::abi::layout_wf::LayoutTable`.
pub open(pub) ghost fn layout_entries_sorted(entries: Seq<(u32, TypeLayoutX)>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < entries.len()) ==> entries.index_at(i).0 < entries.index_at(j).0
    }
}

/// Executable sorted layout table quoting directly to a balanced
/// `tcb::spec::abi::layout_wf::LayoutTable` literal checked by `wf_layout`.
#[derive(Clone, Eq, Quote)]
#[quote_of(tcb::spec::abi::layout_wf::LayoutTable)]
pub struct LayoutTableX {
    /// Strictly ascending `(LayoutId.0, TypeLayoutX)` entries (`child_id < parent_id`).
    pub entries: Vec<(u32, TypeLayoutX)>,
}

impl View for LayoutTableX {
    ghost type V = Seq<(u32, TypeLayoutX)>;

    open(pub) ghost fn view(&self) -> Seq<(u32, TypeLayoutX)> {
        self.entries.view()
    }
}

impl Drop for LayoutTableX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LayoutTableX { entries } = self;
        let _ = entries;
    }
}

impl Default for LayoutTableX {
    fn default() -> (t: LayoutTableX)
        ensures t.len() == 0usize && layout_entries_sorted(t.view())
    {
        LayoutTableX::new()
    }
}

impl LayoutTableX {
    /// Creates an empty `LayoutTableX` without allocating.
    pub fn new() -> (t: LayoutTableX)
        ensures t.len() == 0usize && layout_entries_sorted(t.view())
    {
        LayoutTableX { entries: Vec::new() }
    }

    /// Number of type layouts stored in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.entries.len()
    }

    /// Binary-search lookup of `id` in `self`.
    pub fn get(&self, id: LayoutId) -> (res: Option<&TypeLayoutX>)
        requires layout_entries_sorted(self.view())
        ensures true
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant lo <= hi && hi <= self.entries.len()
            decreases hi - lo
        {
            let mid = lo + ((hi - lo) / 2usize);
            let k = self.entries[mid].0;
            if k == id.0 {
                return Option::Some(&self.entries[mid].1);
            } else if k < id.0 {
                lo = mid + 1usize;
            } else {
                hi = mid;
            }
        }
        Option::None
    }

    /// Appends a strictly greater topological entry `(id, layout)` into `self`.
    pub fn push_topological(&mut self, id: LayoutId, layout: TypeLayoutX) -> (ok: bool) with Alloc
        requires layout_entries_sorted(self.view())
        ensures layout_entries_sorted(self.view())
    {
        if !self.entries.is_empty() {
            let last_id = self.entries[self.entries.len() - 1usize].0;
            if id.0 <= last_id {
                return false;
            }
        }
        self.entries.push((id.0, layout));
        true
    }
}

// ============================================================================
// 2. Untrusted Natural Layout Producer
// ============================================================================

/// Input description of one enum variant fed to the untrusted layout producer.
#[derive(Copy, Clone, Eq, Hash)]
pub struct VariantDesc {
    /// Explicit or sequential discriminant value.
    pub discr: u64,
    /// Optional topological payload `LayoutId` (`Option::None` for unit variants).
    pub payload: Option<u32>,
}

/// Input description of one type fed in topological order to `build_layout_table`.
#[derive(Clone, Eq)]
pub enum TypeDesc {
    /// Primitive machine scalar.
    Scalar(ScalarKind),
    /// Fixed-length array `[elem; count]`.
    Array { elem: u32, count: u64 },
    /// Frozen shared fat slice `&[elem]`.
    Slice { elem: u32 },
    /// Struct with representation attribute and logical field `LayoutId`s.
    Struct { repr: ReprAttr, fields: Vec<u32> },
    /// Enum with representation attribute and variant descriptions.
    Enum { repr: ReprAttr, variants: Vec<VariantDesc> },
}

impl Drop for TypeDesc {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TypeDesc::Struct { repr: _, fields } => {
                let _ = fields;
            }
            TypeDesc::Enum { repr: _, variants } => {
                let _ = variants;
            }
            _ => {}
        }
    }
}

/// Error returned when a type description cannot produce a `wf_layout`-valid layout.
#[derive(Copy, Clone, Eq, Hash)]
pub enum LayoutErr {
    /// Requested `#[repr(align(N))]` floor is not a power of two.
    InvalidAlignFloor { align: u64 },
    /// `#[repr(u8)]` is valid only on enums, never on structs.
    ReprU8OnStruct,
    /// Referenced child `LayoutId` is missing or violates acyclicity (`child >= parent`).
    MissingOrCyclicChild { parent: u32, child: u32 },
    /// Byte size or offset overflowed `u64::MAX`.
    SizeOverflow,
    /// Enum contains duplicate discriminants or a discriminant out of range for `#[repr(u8)]`.
    InvalidDiscriminant { discr: u64 },
}

/// Checked alignment rounding `align_up(off, align)` in `u64`, returning `Option::None` on overflow
/// or non-power-of-two `align`.
pub fn align_up_u64(off: u64, align: u64) -> (aligned: Option<u64>)
    ensures match aligned {
        Option::Some(a) => is_pow2_u64(align)
            && a >= off
            && (a % align) == 0u64
            && (a as Nat) == align_up_nat(off as Nat, align as Nat),
        Option::None => !is_pow2_u64(align) || align_up_nat(off as Nat, align as Nat) > (u64::MAX as Nat),
    }
{
    if !is_pow2_u64(align) {
        return Option::None;
    }
    let mask = align - 1u64;
    match off.checked_add(mask) {
        Option::Some(sum) => Option::Some(sum & !mask),
        Option::None => Option::None,
    }
}

/// Returns the canonical uninhabited niche window of a primitive `ScalarKind` (`bool` -> `[2..=255]`,
/// `char` -> `[0x11_0000..=0xffff_ffff]`), or `Option::None` if every bit pattern is inhabited.
pub open(pub) fn scalar_niche(sk: ScalarKind) -> (ns: Option<NicheSpecX>)
    ensures match ns {
        Option::Some(n) => n.offset == 0u64 && scalar_has_niche(sk, n.width, n.invalid_lo, n.invalid_hi),
        Option::None => true,
    }
{
    match sk {
        ScalarKind::Bool => Option::Some(NicheSpecX {
            offset: 0u64,
            width: 1u8,
            invalid_lo: 2u64,
            invalid_hi: 255u64,
        }),
        ScalarKind::Char => Option::Some(NicheSpecX {
            offset: 0u64,
            width: 4u8,
            invalid_lo: 0x11_0000u64,
            invalid_hi: 0xffff_ffffu64,
        }),
        _ => Option::None,
    }
}

/// Searches `ty` recursively in `table` for an owned uninhabited scalar niche usable by an
/// enclosing `Natural` enum (matches `type_owns_niche`).
pub fn find_niche(table: &LayoutTableX, ty: LayoutId) -> (ns: Option<NicheSpecX>)
    requires layout_entries_sorted(table.view())
    ensures match ns {
        Option::Some(n) => n.invalid_lo <= n.invalid_hi,
        Option::None => true,
    }
    decreases ty.0
{
    let entry = match table.get(ty) {
        Option::Some(e) => e,
        Option::None => return Option::None,
    };
    match &entry.kind {
        TypeLayoutKindX::Scalar(sk) => scalar_niche(*sk),
        TypeLayoutKindX::Struct { repr: _, fields } => {
            let mut best: Option<NicheSpecX> = Option::None;
            for i in 0usize..fields.len() {
                let f = fields[i];
                if f.ty < ty.0 {
                    if let Option::Some(inner) = find_niche(table, LayoutId(f.ty)) {
                        if let Option::Some(shifted) = inner.shift(f.offset) {
                            let take = match best {
                                Option::None => true,
                                Option::Some(prev) => {
                                    (shifted.invalid_hi - shifted.invalid_lo)
                                        > (prev.invalid_hi - prev.invalid_lo)
                                }
                            };
                            if take {
                                best = Option::Some(shifted);
                            }
                        }
                    }
                }
            }
            best
        }
        _ => Option::None,
    }
}

/// Computes the exact matching layout for primitive scalar `sk`.
pub fn compute_scalar_layout(sk: ScalarKind) -> (tl: TypeLayoutX)
    ensures is_pow2_u64(tl.align)
        && (tl.size % tl.align) == 0u64
        && (tl.size, tl.align) == scalar_size_align(sk)
{
    let (size, align) = scalar_size_align(sk);
    TypeLayoutX {
        size,
        align,
        kind: TypeLayoutKindX::Scalar(sk),
    }
}

/// Computes the layout of `[elem; count]` with element stride equal to `elem.size`.
pub fn compute_array_layout(
    table: &LayoutTableX,
    parent_id: u32,
    elem: u32,
    count: u64,
) -> (res: Result<TypeLayoutX, LayoutErr>)
    requires layout_entries_sorted(table.view())
    ensures match res {
        Result::Ok(tl) => is_pow2_u64(tl.align) && (tl.size % tl.align) == 0u64,
        Result::Err(_) => true,
    }
{
    if elem >= parent_id {
        return Result::Err(LayoutErr::MissingOrCyclicChild {
            parent: parent_id,
            child: elem,
        });
    }
    let ce = match table.get(LayoutId(elem)) {
        Option::Some(e) => e,
        Option::None => {
            return Result::Err(LayoutErr::MissingOrCyclicChild {
                parent: parent_id,
                child: elem,
            });
        }
    };
    if !is_pow2_u64(ce.align) {
        return Result::Err(LayoutErr::InvalidAlignFloor { align: ce.align });
    }
    let stride = ce.size;
    let total_size = match count.checked_mul(stride) {
        Option::Some(s) => s,
        Option::None => return Result::Err(LayoutErr::SizeOverflow),
    };
    if (total_size % ce.align) != 0u64 {
        return Result::Err(LayoutErr::SizeOverflow);
    }
    Result::Ok(TypeLayoutX {
        size: total_size,
        align: ce.align,
        kind: TypeLayoutKindX::Array { elem, count, stride },
    })
}

/// Computes the 16-byte `(ptr, len)` fat-pointer layout of `&[elem]`.
pub fn compute_slice_layout(
    table: &LayoutTableX,
    parent_id: u32,
    elem: u32,
) -> (res: Result<TypeLayoutX, LayoutErr>)
    requires layout_entries_sorted(table.view())
    ensures match res {
        Result::Ok(tl) => tl.size == 16u64 && tl.align == 8u64,
        Result::Err(_) => true,
    }
{
    if elem >= parent_id || table.get(LayoutId(elem)).is_none() {
        return Result::Err(LayoutErr::MissingOrCyclicChild { parent: parent_id, child: elem });
    }
    Result::Ok(TypeLayoutX {
        size: 16u64,
        align: 8u64,
        kind: TypeLayoutKindX::Slice { elem },
    })
}

/// Computes struct layout under `repr`:
/// - `ReprAttr::Natural(a)`: sorts fields by descending alignment (breaking ties by source index)
///   to minimize padding, honoring alignment floor `a`;
/// - `ReprAttr::ReprC(a)`: preserves exact source declaration order with C ABI padding;
/// - `ReprAttr::ReprU8(_)`: rejected with `LayoutErr::ReprU8OnStruct`.
pub fn compute_struct_layout(
    table: &LayoutTableX,
    parent_id: u32,
    repr: ReprAttr,
    field_tys: &[u32],
) -> (res: Result<TypeLayoutX, LayoutErr>) with Alloc
    requires layout_entries_sorted(table.view())
    ensures match res {
        Result::Ok(tl) => is_pow2_u64(tl.align)
            && (tl.size % tl.align) == 0u64
            && tl.align >= repr_align_floor(repr),
        Result::Err(_) => true,
    }
{
    match repr {
        ReprAttr::ReprU8(_) => return Result::Err(LayoutErr::ReprU8OnStruct),
        _ => {}
    }
    let floor = repr_align_floor(repr);
    if !is_pow2_u64(floor) {
        return Result::Err(LayoutErr::InvalidAlignFloor { align: floor });
    }
    let n = field_tys.len();
    if n > (u32::MAX as usize) {
        return Result::Err(LayoutErr::SizeOverflow);
    }
    // (field_ix, child_ty, child_size, child_align)
    let mut items: Vec<(u32, u32, u64, u64)> = Vec::with_capacity(n);
    for i in 0usize..n {
        let cty = field_tys[i];
        if cty >= parent_id {
            return Result::Err(LayoutErr::MissingOrCyclicChild {
                parent: parent_id,
                child: cty,
            });
        }
        let ce = match table.get(LayoutId(cty)) {
            Option::Some(e) => e,
            Option::None => {
                return Result::Err(LayoutErr::MissingOrCyclicChild {
                    parent: parent_id,
                    child: cty,
                });
            }
        };
        if !is_pow2_u64(ce.align) {
            return Result::Err(LayoutErr::InvalidAlignFloor { align: ce.align });
        }
        items.push((u32::truncate(i), cty, ce.size, ce.align));
    }
    let is_natural = match repr {
        ReprAttr::Natural(_) => true,
        _ => false,
    };
    if is_natural && items.len() > 1usize {
        // Stable insertion sort: descending alignment, then ascending source field_ix.
        for i in 1usize..items.len() {
            let mut j = i;
            while j > 0usize
                invariant j <= i && i < items.len()
                decreases j
            {
                let prev = items[j - 1usize];
                let curr = items[j];
                let should_swap = (curr.3 > prev.3) || (curr.3 == prev.3 && curr.0 < prev.0);
                if should_swap {
                    items.swap(j - 1usize, j);
                    j -= 1usize;
                } else {
                    break;
                }
            }
        }
    }
    let mut max_align = floor;
    let mut cursor: u64 = 0u64;
    let mut fields: Vec<FieldLayoutX> = Vec::with_capacity(items.len());
    for i in 0usize..items.len() {
        let (field_ix, cty, f_sz, f_al) = items[i];
        if f_al > max_align {
            max_align = f_al;
        }
        let offset = match align_up_u64(cursor, f_al) {
            Option::Some(a) => a,
            Option::None => return Result::Err(LayoutErr::SizeOverflow),
        };
        cursor = match offset.checked_add(f_sz) {
            Option::Some(next) => next,
            Option::None => return Result::Err(LayoutErr::SizeOverflow),
        };
        fields.push(FieldLayoutX { field_ix, offset, ty: cty });
    }
    let total_size = match align_up_u64(cursor, max_align) {
        Option::Some(s) => s,
        Option::None => return Result::Err(LayoutErr::SizeOverflow),
    };
    Result::Ok(TypeLayoutX {
        size: total_size,
        align: max_align,
        kind: TypeLayoutKindX::Struct { repr, fields },
    })
}

/// Computes enum layout under `repr`:
/// - `ReprAttr::Natural(a)`: applies niche optimization whenever one payload variant owns a niche
///   wide enough for all unit variants; otherwise selects the smallest tag width (`0`/`1`/`2`/`4`/`8`);
/// - `ReprAttr::ReprU8(a)`: forces `tag_width = 1`, `niche = None`, validating every discriminant `< 256`;
/// - `ReprAttr::ReprC(a)`: places an explicit C-sized discriminant tag disjoint from all payloads.
pub fn compute_enum_layout(
    table: &LayoutTableX,
    parent_id: u32,
    repr: ReprAttr,
    variants: &[VariantDesc],
) -> (res: Result<TypeLayoutX, LayoutErr>) with Alloc
    requires layout_entries_sorted(table.view())
    ensures match res {
        Result::Ok(tl) => is_pow2_u64(tl.align)
            && (tl.size % tl.align) == 0u64
            && tl.align >= repr_align_floor(repr),
        Result::Err(_) => true,
    }
{
    let floor = repr_align_floor(repr);
    if !is_pow2_u64(floor) {
        return Result::Err(LayoutErr::InvalidAlignFloor { align: floor });
    }
    let is_repr_u8 = match repr {
        ReprAttr::ReprU8(_) => true,
        _ => false,
    };
    let is_repr_c = match repr {
        ReprAttr::ReprC(_) => true,
        _ => false,
    };
    let is_natural = match repr {
        ReprAttr::Natural(_) => true,
        _ => false,
    };

    // Validate distinct discriminants, `#[repr(u8)]` bounds, and topological payload layouts.
    let mut max_discr: u64 = 0u64;
    let mut payload_count: usize = 0usize;
    let mut unit_count: usize = 0usize;
    let mut unique_payload_ty: u32 = 0u32;
    let mut max_payload_align: u64 = 1u64;

    for i in 0usize..variants.len() {
        let v = variants[i];
        if is_repr_u8 && v.discr >= 256u64 {
            return Result::Err(LayoutErr::InvalidDiscriminant { discr: v.discr });
        }
        for j in 0usize..i {
            if variants[j].discr == v.discr {
                return Result::Err(LayoutErr::InvalidDiscriminant { discr: v.discr });
            }
        }
        if v.discr > max_discr {
            max_discr = v.discr;
        }
        match v.payload {
            Option::Some(pty) => {
                if pty >= parent_id {
                    return Result::Err(LayoutErr::MissingOrCyclicChild {
                        parent: parent_id,
                        child: pty,
                    });
                }
                let pe = match table.get(LayoutId(pty)) {
                    Option::Some(e) => e,
                    Option::None => {
                        return Result::Err(LayoutErr::MissingOrCyclicChild {
                            parent: parent_id,
                            child: pty,
                        });
                    }
                };
                if !is_pow2_u64(pe.align) {
                    return Result::Err(LayoutErr::InvalidAlignFloor { align: pe.align });
                }
                if pe.align > max_payload_align {
                    max_payload_align = pe.align;
                }
                payload_count += 1usize;
                unique_payload_ty = pty;
            }
            Option::None => {
                unit_count += 1usize;
            }
        }
    }

    // Attempt Natural niche optimization: 1 payload variant carrying a niche covering all unit discrs.
    if is_natural && payload_count == 1usize && unit_count >= 1usize {
        if let Option::Some(ns) = find_niche(table, LayoutId(unique_payload_ty)) {
            let mut all_fit = true;
            for i in 0usize..variants.len() {
                if variants[i].payload.is_none() {
                    let d = variants[i].discr;
                    if d < ns.invalid_lo || d > ns.invalid_hi {
                        all_fit = false;
                    }
                }
            }
            if all_fit {
                if let Option::Some(pe) = table.get(LayoutId(unique_payload_ty)) {
                    let align = if pe.align > floor { pe.align } else { floor };
                    let size = match align_up_u64(pe.size, align) {
                        Option::Some(s) => s,
                        Option::None => return Result::Err(LayoutErr::SizeOverflow),
                    };
                    let niche_end = match ns.offset.checked_add(ns.width as u64) {
                        Option::Some(end) => end,
                        Option::None => return Result::Err(LayoutErr::SizeOverflow),
                    };
                    if niche_end <= size {
                        let mut out_variants: Vec<VariantLayoutX> = Vec::with_capacity(variants.len());
                        for i in 0usize..variants.len() {
                            let v = variants[i];
                            out_variants.push(VariantLayoutX {
                                discr: v.discr,
                                payload: v.payload,
                                payload_offset: 0u64,
                                uses_niche: v.payload.is_none(),
                            });
                        }
                        return Result::Ok(TypeLayoutX {
                            size,
                            align,
                            kind: TypeLayoutKindX::Enum {
                                repr,
                                tag_offset: 0u64,
                                tag_width: 0u8,
                                niche: Option::Some(ns),
                                variants: out_variants,
                            },
                        });
                    }
                }
            }
        }
    }

    // Non-niche layout: select explicit discriminant tag width.
    let tag_width: u8 = if is_repr_u8 {
        1u8
    } else if is_repr_c {
        if max_discr <= 0xffff_ffffu64 { 4u8 } else { 8u8 }
    } else if variants.len() <= 1usize {
        0u8
    } else if max_discr <= 0xffu64 {
        1u8
    } else if max_discr <= 0xffffu64 {
        2u8
    } else if max_discr <= 0xffff_ffffu64 {
        4u8
    } else {
        8u8
    };

    let tag_align: u64 = if tag_width == 0u8 { 1u64 } else { tag_width as u64 };
    let mut enum_align = floor;
    if tag_align > enum_align {
        enum_align = tag_align;
    }
    if max_payload_align > enum_align {
        enum_align = max_payload_align;
    }

    let mut max_end: u64 = tag_width as u64;
    let mut out_variants: Vec<VariantLayoutX> = Vec::with_capacity(variants.len());
    for i in 0usize..variants.len() {
        let v = variants[i];
        match v.payload {
            Option::Some(pty) => {
                let pe = match table.get(LayoutId(pty)) {
                    Option::Some(e) => e,
                    Option::None => {
                        return Result::Err(LayoutErr::MissingOrCyclicChild {
                            parent: parent_id,
                            child: pty,
                        });
                    }
                };
                let pay_off = match align_up_u64(tag_width as u64, pe.align) {
                    Option::Some(a) => a,
                    Option::None => return Result::Err(LayoutErr::SizeOverflow),
                };
                let pay_end = match pay_off.checked_add(pe.size) {
                    Option::Some(end) => end,
                    Option::None => return Result::Err(LayoutErr::SizeOverflow),
                };
                if pay_end > max_end {
                    max_end = pay_end;
                }
                out_variants.push(VariantLayoutX {
                    discr: v.discr,
                    payload: Option::Some(pty),
                    payload_offset: pay_off,
                    uses_niche: false,
                });
            }
            Option::None => {
                out_variants.push(VariantLayoutX {
                    discr: v.discr,
                    payload: Option::None,
                    payload_offset: 0u64,
                    uses_niche: false,
                });
            }
        }
    }

    let total_size = match align_up_u64(max_end, enum_align) {
        Option::Some(s) => s,
        Option::None => return Result::Err(LayoutErr::SizeOverflow),
    };
    Result::Ok(TypeLayoutX {
        size: total_size,
        align: enum_align,
        kind: TypeLayoutKindX::Enum {
            repr,
            tag_offset: 0u64,
            tag_width,
            niche: Option::None,
            variants: out_variants,
        },
    })
}

/// Builds a complete topologically ordered `LayoutTableX` from `descs[0..descs.len())` (assigning
/// `LayoutId(i)` to `descs[i]`), ready to be quoted and kernel-checked by `wf_layout`.
pub fn build_layout_table(descs: &[TypeDesc]) -> (res: Result<LayoutTableX, LayoutErr>) with Alloc
    ensures match res {
        Result::Ok(table) => table.len() == descs.len() && layout_entries_sorted(table.view()),
        Result::Err(_) => true,
    }
{
    if descs.len() > (u32::MAX as usize) {
        return Result::Err(LayoutErr::SizeOverflow);
    }
    let mut table = LayoutTableX::new();
    for i in 0usize..descs.len()
        invariant table.len() == i && layout_entries_sorted(table.view())
    {
        let id = u32::truncate(i);
        let tl = match &descs[i] {
            TypeDesc::Scalar(sk) => compute_scalar_layout(*sk),
            TypeDesc::Array { elem, count } => compute_array_layout(&table, id, *elem, *count)?,
            TypeDesc::Slice { elem } => compute_slice_layout(&table, id, *elem)?,
            TypeDesc::Struct { repr, fields } => {
                compute_struct_layout(&table, id, *repr, fields.as_slice())?
            }
            TypeDesc::Enum { repr, variants } => {
                compute_enum_layout(&table, id, *repr, variants.as_slice())?
            }
        };
        let pushed = table.push_topological(LayoutId(id), tl);
        if !pushed {
            return Result::Err(LayoutErr::SizeOverflow);
        }
    }
    Result::Ok(table)
}

// ============================================================================
// 3. Ghost Bridge to `wf_layout` & Laws
// ============================================================================

/// Ghost predicate asserting that a quoted `LayoutTable` passes kernel well-formedness
/// `tcb::spec::abi::layout_wf::wf_layout`.
pub open(pub) ghost fn layout_table_valid(table: &LayoutTable) -> Prop {
    wf_layout(table) == true
}

/// Every primitive `ScalarKind` layout produced by `compute_scalar_layout` has a power-of-two
/// alignment matching `scalar_size_align`.
#[simp]
pub law scalar_layout_matches_syscall_abi(sk: ScalarKind)
    ensures (compute_scalar_layout(sk).size, compute_scalar_layout(sk).align) == scalar_size_align(sk)
        && is_pow2_u64(compute_scalar_layout(sk).align)
    by crush([compute_scalar_layout::ensures(sk)]);

/// `LayoutTableX::new()` is empty and trivially sorted.
#[simp]
pub law layout_table_new_sorted()
    ensures LayoutTableX::new().len() == 0usize && layout_entries_sorted(LayoutTableX::new().view())
    by crush([LayoutTableX::new::ensures()]);
