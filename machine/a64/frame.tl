//! AArch64 (A64) stack frame layout, frameless leaf functions, spill-slot reuse, `FrameTable`
//! entry construction, and mandatory refusal of > 4 KB frames without stack probes
//! (`machine/a64/frame.tl`).:
//!
//! - Frameless leaf optimization: functions with zero spills, zero stack-allocated locals, zero
//!   callee-saved clobbers, and zero calls allocate a 0-byte frame (`sp` untouched, no `stp x29, x30`);
//! - Spill-slot reuse: disjoint live-interval spill slots share the same `[off, off + sz)` frame
//!   offset to minimize stack consumption;
//! - 16-byte AAPCS64 stack alignment and `FrameEntryX` generation for the image's `FrameTable`
//!   printed with `exe_satisfies`;
//! - Hard refusal of any frame `> 4096` bytes (`A64_GUARD_MIN_BYTES`) lacking a stack probe,
//!   and automatic probe-prologue flagging for every frame `> 1024` bytes (`A64_PROBE_THRESHOLD_BYTES`).

use crate::a64::dialect::{A64PhysD, A64PhysOpX, REG_FP, REG_LR};
use crate::a64::ra::{
    A64_GUARD_MIN_BYTES, A64_PROBE_THRESHOLD_BYTES, A64_STACK_ALIGN_BYTES, CalleeSaveRecordX,
};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use door::types::SymId;
use ir::dialect::tree_entries_sorted;
use ir::fun::{FunArena, Inst, Term};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u32, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;
use std::hash::Hash;

// ---- Frame Slot & Error Types -----------------------------------------------------------------------

/// Purpose of one byte-addressed slot inside an A64 stack frame.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum FrameSlotKind {
    /// Register-allocator spill slot (eligible for live-range reuse).
    Spill,
    /// Address-taken or aggregate local variable slot.
    LocalAgg,
    /// Callee-saved GPR save slot (`x19..x28`).
    CalleeSave,
    /// Saved `(x29/fp, x30/lr)` frame-record pair.
    FpLrSave,
    /// Outgoing stacked call argument slot beyond `x0..x7`.
    OutgoingArg,
}

/// One concrete byte-addressed stack slot inside a function's A64 stack frame.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct FrameSlot {
    /// Slot identifier within the function's frame plan.
    pub id: u32,
    /// Slot classification.
    pub kind: FrameSlotKind,
    /// Non-negative byte offset relative to post-prologue `sp`.
    pub offset: u32,
    /// Byte size of the slot (`> 0`).
    pub size: u32,
    /// Required byte alignment (power of two).
    pub align: u32,
}

/// Live-range interval `[start_pt, end_pt]` for spill-slot coalescing/reuse.
#[derive(Copy, Clone, Eq)]
pub struct SpillInterval {
    /// Logical spill slot ID before coalescing.
    pub spill_id: u32,
    /// Linearized start instruction ordinal.
    pub start_pt: u32,
    /// Linearized end instruction ordinal (`start_pt <= end_pt`).
    pub end_pt: u32,
    /// Required byte size.
    pub size: u32,
    /// Required byte alignment.
    pub align: u32,
}

/// Refusal reasons returned when constructing or validating an A64 stack frame.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum FrameErr {
    /// Refused frame strictly larger than `G = 4096` bytes lacking a stack-probe prologue.
    UnprobedLargeFrame {
        /// Requested total frame bytes (`> 4096`).
        frame_bytes: u32,
        /// Minimum guard page size (`4096`).
        guard_min: u32,
    },
    /// Frame size is not a multiple of AAPCS64's 16-byte stack alignment.
    UnalignedFrame(u32),
    /// A slot extends past `frame_bytes + outgoing_arg_bytes` or has zero size.
    SlotOutOfBounds(u32),
    /// Requested frame size exceeds the 32-bit safe frame cap.
    ExcessiveFrame(u32),
}

// ---- `FrameLayout` & `FrameEntryX` (`pcb::top::FrameEntry` Mirror) ----------------------------------

/// Complete A64 stack frame layout for one compiled function.
#[derive(Clone, Eq, Default)]
pub struct FrameLayout {
    /// Total 16-byte-aligned local stack allocation subtracted from `sp` in the prologue.
    pub frame_bytes: u32,
    /// Outgoing stacked argument area byte size included in `frame_bytes`.
    pub outgoing_arg_bytes: u32,
    /// Whether this function is a frameless leaf (`frame_bytes == 0`, no `fp`/`lr` save).
    pub is_frameless_leaf: bool,
    /// Whether the compiler emits a 4 KB stride probe prologue (`frame_bytes > 1024`).
    pub needs_probe: bool,
    /// Whether the emitted function carries the certified 4 KB probe prologue.
    pub has_probe: bool,
    /// Saved callee-saved register record (`x19..x30`).
    pub callee_save: CalleeSaveRecordX,
    /// Assigned concrete frame slots (after spill-slot reuse).
    pub slots: Vec<FrameSlot>,
}

impl Drop for FrameLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FrameLayout {
            frame_bytes: _,
            outgoing_arg_bytes: _,
            is_frameless_leaf: _,
            needs_probe: _,
            has_probe: _,
            callee_save,
            slots,
        } = self;
        let _ = (callee_save, slots);
    }
}

/// Ghost validity predicate for `FrameLayout`: 16-byte aligned, frameless leaf has 0 bytes,
/// frames `> 4096` MUST have `has_probe == true`, and every slot fits within `frame_bytes`.
pub open(pub) ghost fn frame_layout_valid(fl: &FrameLayout) -> bool {
    (fl.frame_bytes % A64_STACK_ALIGN_BYTES) == 0u32
        && (!fl.is_frameless_leaf || fl.frame_bytes == 0u32)
        && (fl.frame_bytes <= A64_GUARD_MIN_BYTES || fl.has_probe)
        && forall i in 0..fl.slots.view().len() {
            let s = fl.slots.view().index_at(i);
            s.size > 0u32 && ((s.offset as Nat) + (s.size as Nat) <= (fl.frame_bytes as Nat))
        }
}

/// Executable mirror of `pcb::top::FrameEntry` (`pcb/top.tl`), emitted into
/// the image's `FrameTable` so `stack_need(img, frames)` certifies exact stack usage.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::top::FrameEntry)]
pub struct FrameEntryX {
    /// Symbol-table identifier of the function or extern.
    pub sym: SymId,
    /// Certified stack frame byte consumption of this function alone.
    pub frame_bytes: u32,
    /// Direct callees invoked by this function.
    pub callees: Vec<SymId>,
    /// Whether this function performs an indirect call (`blr`, forcing `NatInf::Inf` need).
    pub has_indirect_call: bool,
}

impl Drop for FrameEntryX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FrameEntryX {
            sym: _,
            frame_bytes: _,
            callees,
            has_indirect_call: _,
        } = self;
        let _ = callees;
    }
}

// ---- Frame Planning, Frameless Leaves, Spill Reuse & Probe-Requirement Gate -------------------------

/// Rounds `bytes` up to the next multiple of 16 bytes (AAPCS64 stack alignment).
pub open(pub) fn align_frame_16(bytes: u32) -> (aligned: u32)
    requires bytes <= u32::MAX - 15u32
    ensures (aligned % A64_STACK_ALIGN_BYTES) == 0u32
        && aligned >= bytes
        && aligned < bytes + A64_STACK_ALIGN_BYTES
{
    let rem = bytes % A64_STACK_ALIGN_BYTES;
    if rem == 0u32 {
        bytes
    } else {
        bytes + (A64_STACK_ALIGN_BYTES - rem)
    }
}

/// Checks whether a frame of `(frame_bytes, has_probe)` obeys the mandatory > 4 KB probe rule:
/// refuses `frame_bytes > 4096` whenever `has_probe == false`.
pub open(pub) fn verify_frame_requires_probe(
    frame_bytes: u32,
    has_probe: bool,
) -> (r: Result<(), FrameErr>)
    ensures match r {
        Result::Ok(()) => (frame_bytes % A64_STACK_ALIGN_BYTES) == 0u32
            && (frame_bytes <= A64_GUARD_MIN_BYTES || has_probe),
        Result::Err(_) => (frame_bytes % A64_STACK_ALIGN_BYTES) != 0u32
            || (frame_bytes > A64_GUARD_MIN_BYTES && !has_probe),
    }
{
    if (frame_bytes % A64_STACK_ALIGN_BYTES) != 0u32 {
        Result::Err(FrameErr::UnalignedFrame(frame_bytes))
    } else if frame_bytes > A64_GUARD_MIN_BYTES && !has_probe {
        Result::Err(FrameErr::UnprobedLargeFrame {
            frame_bytes,
            guard_min: A64_GUARD_MIN_BYTES,
        })
    } else {
        Result::Ok(())
    }
}

/// Rounds `off` up to a multiple of `align` (clamping `align == 0` to `1`) in checked `u32`.
fn align_up_slot_u32(off: u32, align: u32) -> Option<u32> {
    let al = if align == 0u32 { 1u32 } else { align };
    let rem = off % al;
    if rem == 0u32 {
        Option::Some(off)
    } else {
        off.checked_add(al - rem)
    }
}

/// Determines whether physical function `fp` qualifies as a frameless leaf (zero calls, zero
/// stack spills/locals, zero clobbered callee-saved registers).
pub fn is_frameless_leaf<Wo: Oracle, X: Exts>(
    fp: &FunArena<A64PhysD<Wo, X>>,
    callee_save: &CalleeSaveRecordX,
    spill_count: u32,
    local_bytes: u32,
) -> (leaf: bool)
    requires tree_entries_sorted(fp.blocks.view())
    ensures leaf ==> (spill_count == 0u32 && local_bytes == 0u32)
{
    if spill_count != 0u32 || local_bytes != 0u32 {
        return false;
    }
    if !callee_save.save_slots.is_empty() || !callee_save.saved_mask.is_empty() {
        return false;
    }
    for r in 19u32..31u32 {
        if callee_save.clobbered_mask.test(r) {
            return false;
        }
    }
    if callee_save.clobbered_mask.test(REG_FP) || callee_save.clobbered_mask.test(REG_LR) {
        return false;
    }
    let blks = fp.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let blk = &blks[bi].1;
        for ai in 0usize..blk.body.len() {
            match &blk.body[ai].0 {
                Inst::Call(_, _) | Inst::CallInd(_, _) => return false,
                Inst::Op(A64PhysOpX::ProbeTouch(_), _) => return false,
                _ => {}
            }
        }
        match &blk.term {
            Term::TailCall(_, _) => return false,
            _ => {}
        }
    }
    true
}

/// Assigns concrete byte offsets to spill intervals starting at `base_offset`, reusing physical
/// stack slots across non-overlapping `[start_pt, end_pt]` intervals.
pub fn assign_reusable_spill_slots(
    base_offset: u32,
    intervals: &[SpillInterval],
) -> (out: (Vec<FrameSlot>, u32)) with Alloc
    ensures out.0.len() == intervals.len() && out.1 >= base_offset
{
    let n = intervals.len();
    let mut order: Vec<usize> = Vec::with_capacity(n);
    for i in 0usize..n {
        order.push(i);
    }
    // Sort interval indices by ascending start_pt, breaking ties by spill_id.
    if n > 1usize {
        for i in 1usize..n {
            let mut j = i;
            while j > 0usize
                invariant j <= i && i < n
                decreases j
            {
                let a = intervals[order[j - 1usize]];
                let b = intervals[order[j]];
                let swap_needed = (b.start_pt < a.start_pt)
                    || (b.start_pt == a.start_pt && b.spill_id < a.spill_id);
                if swap_needed {
                    order.swap(j - 1usize, j);
                    j -= 1usize;
                } else {
                    break;
                }
            }
        }
    }

    let placeholder = FrameSlot {
        id: 0u32,
        kind: FrameSlotKind::Spill,
        offset: base_offset,
        size: 8u32,
        align: 8u32,
    };
    let mut assigned: Vec<FrameSlot> = Vec::filled(n, placeholder);
    // Pool entries: (offset, size, align, free_after_pt)
    let mut pool: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut cursor: u32 = base_offset;

    for oi in 0usize..n {
        let orig_idx = order[oi];
        let iv = intervals[orig_idx];
        let sz = if iv.size == 0u32 { 8u32 } else { iv.size };
        let al = if iv.align == 0u32 { 8u32 } else { iv.align };

        let mut reused_idx: Option<usize> = Option::None;
        for pi in 0usize..pool.len() {
            let p = pool[pi];
            if p.1 >= sz && p.2 >= al && p.3 < iv.start_pt {
                reused_idx = Option::Some(pi);
                break;
            }
        }
        let slot_off = match reused_idx {
            Option::Some(pi) => {
                let p = pool[pi];
                pool.update(pi, |entry| entry.3 = iv.end_pt);
                p.0
            }
            Option::None => {
                let off = match align_up_slot_u32(cursor, al) {
                    Option::Some(a) => a,
                    Option::None => cursor,
                };
                let next_cur = match off.checked_add(sz) {
                    Option::Some(c) => c,
                    Option::None => u32::MAX,
                };
                cursor = next_cur;
                pool.push((off, sz, al, iv.end_pt));
                off
            }
        };
        assigned.update(orig_idx, |slot| {
            *slot = FrameSlot {
                id: iv.spill_id,
                kind: FrameSlotKind::Spill,
                offset: slot_off,
                size: sz,
                align: al,
            };
        });
    }
    (assigned, cursor)
}

/// Computes the complete `FrameLayout` for physical function `fp`, enabling frameless leaves,
/// spill-slot reuse, callee-save slot packing, and automatic probe flagging for `> 1024` B frames.
pub fn plan_frame_layout<Wo: Oracle, X: Exts>(
    fp: &FunArena<A64PhysD<Wo, X>>,
    mut callee_save: CalleeSaveRecordX,
    spills: &[SpillInterval],
    local_bytes: u32,
    outgoing_arg_bytes: u32,
    allow_probes: bool,
) -> (r: Result<FrameLayout, FrameErr>) with Alloc
    requires tree_entries_sorted(fp.blocks.view())
    ensures match r {
        Result::Ok(fl) => frame_layout_valid(&fl)
            && (fl.frame_bytes > A64_PROBE_THRESHOLD_BYTES ==> fl.needs_probe),
        Result::Err(_) => true,
    }
{
    if spills.len() > (u32::MAX as usize) {
        return Result::Err(FrameErr::ExcessiveFrame(u32::MAX));
    }
    if outgoing_arg_bytes == 0u32
        && is_frameless_leaf(fp, &callee_save, u32::truncate(spills.len()), local_bytes)
    {
        return Result::Ok(FrameLayout {
            frame_bytes: 0u32,
            outgoing_arg_bytes: 0u32,
            is_frameless_leaf: true,
            needs_probe: false,
            has_probe: false,
            callee_save,
            slots: Vec::new(),
        });
    }

    let mut slots: Vec<FrameSlot> = Vec::new();
    let mut cursor: u32 = 0u32;
    let mut next_slot_id: u32 = 0u32;

    // 1. Outgoing stacked call argument area at [0, outgoing_arg_bytes).
    if outgoing_arg_bytes > 0u32 {
        slots.push(FrameSlot {
            id: next_slot_id,
            kind: FrameSlotKind::OutgoingArg,
            offset: 0u32,
            size: outgoing_arg_bytes,
            align: 8u32,
        });
        next_slot_id = next_slot_id.wrapping_add(1u32);
        cursor = match align_up_slot_u32(outgoing_arg_bytes, 8u32) {
            Option::Some(c) => c,
            Option::None => return Result::Err(FrameErr::ExcessiveFrame(outgoing_arg_bytes)),
        };
    }

    // 2. Local aggregate / address-taken variable area.
    if local_bytes > 0u32 {
        let local_off = match align_up_slot_u32(cursor, 8u32) {
            Option::Some(a) => a,
            Option::None => return Result::Err(FrameErr::ExcessiveFrame(cursor)),
        };
        let next_cur = match local_off.checked_add(local_bytes) {
            Option::Some(c) => c,
            Option::None => return Result::Err(FrameErr::ExcessiveFrame(local_bytes)),
        };
        slots.push(FrameSlot {
            id: next_slot_id,
            kind: FrameSlotKind::LocalAgg,
            offset: local_off,
            size: local_bytes,
            align: 8u32,
        });
        next_slot_id = next_slot_id.wrapping_add(1u32);
        cursor = next_cur;
    }

    // 3. Coalesced / reused register-allocator spill slots.
    if !spills.is_empty() {
        let (spill_slots, spill_end) = assign_reusable_spill_slots(cursor, spills);
        for i in 0usize..spill_slots.len() {
            slots.push(spill_slots[i]);
        }
        cursor = spill_end;
    }

    // 4. Callee-saved GPR slots (x19..x28) plus (fp, lr) frame record pair.
    let mut updated_saves: Vec<(u32, u32)> = Vec::new();
    for r in 19u32..29u32 {
        if callee_save.clobbered_mask.test(r) || callee_save.saved_mask.test(r) {
            let save_off = match align_up_slot_u32(cursor, 8u32) {
                Option::Some(a) => a,
                Option::None => return Result::Err(FrameErr::ExcessiveFrame(cursor)),
            };
            let next_cur = match save_off.checked_add(8u32) {
                Option::Some(c) => c,
                Option::None => return Result::Err(FrameErr::ExcessiveFrame(cursor)),
            };
            callee_save.saved_mask.set(r);
            callee_save.restored_mask.set(r);
            updated_saves.push((r, save_off));
            slots.push(FrameSlot {
                id: next_slot_id,
                kind: FrameSlotKind::CalleeSave,
                offset: save_off,
                size: 8u32,
                align: 8u32,
            });
            next_slot_id = next_slot_id.wrapping_add(1u32);
            cursor = next_cur;
        }
    }

    // Reserve 16-byte (x29/fp, x30/lr) frame record at the top of any non-frameless frame.
    let fplr_off = match align_up_slot_u32(cursor, 16u32) {
        Option::Some(a) => a,
        Option::None => return Result::Err(FrameErr::ExcessiveFrame(cursor)),
    };
    let fplr_end = match fplr_off.checked_add(16u32) {
        Option::Some(c) => c,
        Option::None => return Result::Err(FrameErr::ExcessiveFrame(cursor)),
    };
    callee_save.saved_mask.set(REG_FP);
    callee_save.restored_mask.set(REG_FP);
    callee_save.saved_mask.set(REG_LR);
    callee_save.restored_mask.set(REG_LR);
    updated_saves.push((REG_FP, fplr_off));
    updated_saves.push((REG_LR, fplr_off + 8u32));
    callee_save.save_slots = updated_saves;
    slots.push(FrameSlot {
        id: next_slot_id,
        kind: FrameSlotKind::FpLrSave,
        offset: fplr_off,
        size: 16u32,
        align: 16u32,
    });
    cursor = fplr_end;

    if cursor > (u32::MAX - 15u32) {
        return Result::Err(FrameErr::ExcessiveFrame(cursor));
    }
    let frame_bytes = align_frame_16(cursor);
    let needs_probe = frame_bytes > A64_PROBE_THRESHOLD_BYTES;
    let has_probe = needs_probe && allow_probes;
    verify_frame_requires_probe(frame_bytes, has_probe)?;

    for i in 0usize..slots.len() {
        let s = slots[i];
        if s.size == 0u32 {
            return Result::Err(FrameErr::SlotOutOfBounds(s.id));
        }
        match s.offset.checked_add(s.size) {
            Option::Some(end) => {
                if end > frame_bytes {
                    return Result::Err(FrameErr::SlotOutOfBounds(s.id));
                }
            }
            Option::None => return Result::Err(FrameErr::SlotOutOfBounds(s.id)),
        }
    }

    Result::Ok(FrameLayout {
        frame_bytes,
        outgoing_arg_bytes,
        is_frameless_leaf: false,
        needs_probe,
        has_probe,
        callee_save,
        slots,
    })
}

/// Builds the certified `FrameEntryX` for `sym` from `layout` and direct callee symbols, ready for
/// insertion into the image's `FrameTable`.
pub fn build_frame_entry(
    sym: SymId,
    layout: &FrameLayout,
    callees: Vec<SymId>,
    has_indirect_call: bool,
) -> (entry: FrameEntryX)
    requires frame_layout_valid(layout)
    ensures entry.sym == sym
        && entry.frame_bytes == layout.frame_bytes
        && entry.has_indirect_call == has_indirect_call
{
    FrameEntryX {
        sym,
        frame_bytes: layout.frame_bytes,
        callees,
        has_indirect_call,
    }
}
