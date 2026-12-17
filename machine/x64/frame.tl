//! x86-64 System V AMD64 stack frame layout, 16-byte stack alignment prior to `call`, frameless
//! leaf functions, spill-slot reuse, `FrameTable` entry construction, and mandatory refusal of
//! `> 4 KB` frames without stack probes (`machine/x64/frame.tl`).:
//!
//! - SysV AMD64 call-site alignment: `call` pushes an 8-byte return address so at function entry
//!   `rsp % 16 == 8`; any non-leaf prologue maintains `(8 + pushed_callee_bytes + frame_bytes) % 16 == 0`
//!   so `rsp` is strictly 16-byte aligned prior to every outgoing `call`;
//! - Frameless leaf optimization: leaf functions with zero spills, zero stack-allocated locals,
//!   and zero clobbered callee-saved registers (`rbx`/`rbp`/`r12-r15`) emit a 0-byte frame;
//! - Spill-slot reuse across disjoint live intervals;
//! - `FrameEntryX` (`#[quote_of(pcb::top::FrameEntry)]`) emission for the image's `FrameTable`;
//! - Hard refusal of any frame `> 4096` bytes (`X64_GUARD_MIN_BYTES`) lacking an `r11`-counted
//!   4 KiB stack-probe prologue, and automatic probe flagging above `1024` bytes.

use crate::x64::dialect::{
    REG_R12, REG_R13, REG_R14, REG_R15, REG_RBP, REG_RBX, X64PhysD, X64PhysOpX,
};
use crate::x64::ra::{
    X64_GUARD_MIN_BYTES, X64_PROBE_THRESHOLD_BYTES, X64_RED_ZONE_BYTES, X64_STACK_ALIGN_BYTES,
    X64CalleeSaveRecordX,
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
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;

// ---- Frame Slot & Error Types -----------------------------------------------------------------------

/// Byte size of the return address pushed onto the stack by x86-64 `call` (`8`).
pub const X64_RET_ADDR_BYTES: u32 = 8u32;

/// Purpose of one byte-addressed slot inside an x86-64 SysV stack frame.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum FrameSlotKind {
    /// Register-allocator spill slot (eligible for live-range reuse).
    Spill,
    /// Address-taken or aggregate local variable slot.
    LocalAgg,
    /// Callee-saved GPR save slot (`rbx`, `r12..=r15`).
    CalleeSave,
    /// Saved frame pointer slot (`push rbp`).
    RbpSave,
    /// Outgoing stacked call argument slot beyond `rdi, rsi, rdx, rcx, r8, r9`.
    OutgoingArg,
}

/// One concrete byte-addressed stack slot inside a function's x86-64 stack frame.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct FrameSlot {
    /// Slot identifier within the function's frame plan.
    pub id: u32,
    /// Slot classification.
    pub kind: FrameSlotKind,
    /// Non-negative byte offset relative to post-prologue `rsp`.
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

/// Refusal reasons returned when constructing or validating an x86-64 SysV stack frame.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum FrameErr {
    /// Refused frame strictly larger than `G = 4096` bytes lacking a stack-probe prologue.
    UnprobedLargeFrame {
        /// Requested local stack subtraction in bytes (`> 4096`).
        frame_bytes: u32,
        /// Minimum guard page size (`4096`).
        guard_min: u32,
    },
    /// Frame + pushed callee saves + 8-byte return address fails 16-byte SysV `call` alignment.
    MisalignedCallStack {
        /// Local stack subtraction in bytes.
        frame_bytes: u32,
        /// Bytes pushed by prologue `push` instructions (`rbp` + saved `rbx`/`r12-r15`).
        pushed_callee_bytes: u32,
    },
    /// Pushed callee-save byte count is not a multiple of 8 bytes.
    UnalignedPushes(u32),
    /// A slot extends past `frame_bytes` or has zero size.
    SlotOutOfBounds(u32),
    /// Requested frame size exceeds the 32-bit safe frame cap.
    ExcessiveFrame(u32),
}

// ---- `FrameLayout` & `FrameEntryX` (`pcb::top::FrameEntry` Mirror) ----------------------------------

/// Complete x86-64 SysV stack frame layout for one compiled function.
#[derive(Clone, Eq, Default)]
pub struct FrameLayout {
    /// Local stack subtraction (`sub rsp, frame_bytes`) performed after callee-save pushes.
    pub frame_bytes: u32,
    /// Bytes pushed by prologue `push` instructions (`rbp` + saved `rbx`/`r12-r15`, `% 8 == 0`).
    pub pushed_callee_bytes: u32,
    /// Outgoing stacked argument area byte size included in `frame_bytes`.
    pub outgoing_arg_bytes: u32,
    /// Whether the prologue establishes a frame pointer (`push rbp; mov rbp, rsp`).
    pub pushes_rbp: bool,
    /// Whether this function is a frameless leaf (`frame_bytes == 0`, `pushed_callee_bytes == 0`).
    pub is_frameless_leaf: bool,
    /// Whether a leaf function places small spills in the 128-byte SysV red zone below `rsp`.
    pub uses_red_zone: bool,
    /// Whether the compiler emits a 4 KiB `r11`-counted probe prologue (`frame_bytes > 1024`).
    pub needs_probe: bool,
    /// Whether the emitted function carries the certified 4 KiB probe prologue.
    pub has_probe: bool,
    /// Saved SysV callee-saved register record (`rbx`, `rbp`, `r12..=r15`).
    pub callee_save: X64CalleeSaveRecordX,
    /// Assigned concrete frame slots (after spill-slot reuse).
    pub slots: Vec<FrameSlot>,
}

impl Drop for FrameLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FrameLayout {
            frame_bytes: _,
            pushed_callee_bytes: _,
            outgoing_arg_bytes: _,
            pushes_rbp: _,
            is_frameless_leaf: _,
            uses_red_zone: _,
            needs_probe: _,
            has_probe: _,
            callee_save,
            slots,
        } = self;
        let _ = (callee_save, slots);
    }
}

impl FrameLayout {
    /// Total stack bytes consumed by one activation of this function, including the 8-byte return
    /// address pushed by `call`, prologue callee-save pushes, and local `frame_bytes`.
    pub open(pub) fn total_stack_bytes(&self) -> (total: u32)
        requires (self.pushed_callee_bytes as Nat) + (self.frame_bytes as Nat) + 8 <= (u32::MAX as Nat)
        ensures (total as Nat) == 8 + (self.pushed_callee_bytes as Nat) + (self.frame_bytes as Nat)
    {
        X64_RET_ADDR_BYTES + self.pushed_callee_bytes + self.frame_bytes
    }
}

/// Ghost validity predicate for x86-64 `FrameLayout`:
/// - `pushed_callee_bytes % 8 == 0` and `frame_bytes % 8 == 0`;
/// - non-frameless functions keep `(8 + pushed_callee_bytes + frame_bytes) % 16 == 0` so `rsp` is
///   16-byte aligned before every `call`;
/// - frameless leaves have `frame_bytes == 0` and `pushed_callee_bytes == 0`;
/// - frames `> 4096` bytes MUST have `has_probe == true`;
/// - every slot fits inside `[0, frame_bytes)` (or the 128-byte red zone when `uses_red_zone`).
pub open(pub) ghost fn frame_layout_valid(fl: &FrameLayout) -> bool {
    (fl.pushed_callee_bytes % 8u32) == 0u32
        && (fl.frame_bytes % 8u32) == 0u32
        && (!fl.is_frameless_leaf
            || (fl.frame_bytes == 0u32 && fl.pushed_callee_bytes == 0u32))
        && (fl.is_frameless_leaf
            || (((X64_RET_ADDR_BYTES as Nat)
                + (fl.pushed_callee_bytes as Nat)
                + (fl.frame_bytes as Nat))
                % (X64_STACK_ALIGN_BYTES as Nat))
                == 0)
        && (fl.frame_bytes <= X64_GUARD_MIN_BYTES || fl.has_probe)
        && (!fl.uses_red_zone || (fl.is_frameless_leaf && fl.outgoing_arg_bytes == 0u32))
        && forall i in 0..fl.slots.view().len() {
            let s = fl.slots.view().index_at(i);
            let cap: Nat = if fl.uses_red_zone {
                X64_RED_ZONE_BYTES as Nat
            } else {
                fl.frame_bytes as Nat
            };
            s.size > 0u32 && ((s.offset as Nat) + (s.size as Nat) <= cap)
        }
}

/// Executable mirror of `pcb::top::FrameEntry` (`pcb/top.tl`), emitted into
/// the image's `FrameTable` so `stack_need(img, frames)` certifies exact stack usage.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::top::FrameEntry)]
pub struct FrameEntryX {
    /// Symbol-table identifier of the function or extern.
    pub sym: SymId,
    /// Certified total stack byte consumption of this function (`ret_addr + pushes + frame_bytes`).
    pub frame_bytes: u32,
    /// Direct callees invoked by this function.
    pub callees: Vec<SymId>,
    /// Whether this function performs an indirect call (`call r/m64`, forcing `NatInf::Inf` need).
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

// ---- SysV 16-Byte Call Alignment, Frameless Leaves, Spill Reuse & Probe-Requirement Gate ------------

/// Computes the minimal local subtraction `aligned >= local_bytes` (`aligned % 8 == 0`) such that
/// `(8 + pushed_callee_bytes + aligned) % 16 == 0`, guaranteeing 16-byte `rsp` alignment prior
/// to every outgoing `call` under System V AMD64.
pub open(pub) fn align_frame_for_call_16(
    local_bytes: u32,
    pushed_callee_bytes: u32,
) -> (aligned: u32)
    requires (pushed_callee_bytes % 8u32) == 0u32
    requires (local_bytes as Nat) + 16 <= (u32::MAX as Nat)
    ensures aligned >= local_bytes
        && aligned < local_bytes + X64_STACK_ALIGN_BYTES
        && (aligned % 8u32) == 0u32
        && (((X64_RET_ADDR_BYTES as Nat)
            + (pushed_callee_bytes as Nat)
            + (aligned as Nat))
            % (X64_STACK_ALIGN_BYTES as Nat))
            == 0
{
    let total_mod = ((X64_RET_ADDR_BYTES % X64_STACK_ALIGN_BYTES)
        + (pushed_callee_bytes % X64_STACK_ALIGN_BYTES)
        + (local_bytes % X64_STACK_ALIGN_BYTES))
        % X64_STACK_ALIGN_BYTES;
    if total_mod == 0u32 {
        local_bytes
    } else {
        local_bytes + (X64_STACK_ALIGN_BYTES - total_mod)
    }
}

/// Checks whether a non-leaf frame `(frame_bytes, pushed_callee_bytes, has_probe)` obeys both
/// SysV 16-byte call alignment and the mandatory `> 4 KB` probe rule.
pub open(pub) fn verify_frame_requires_probe(
    frame_bytes: u32,
    pushed_callee_bytes: u32,
    has_probe: bool,
) -> (r: Result<(), FrameErr>)
    ensures match r {
        Result::Ok(()) => (pushed_callee_bytes % 8u32) == 0u32
            && (((X64_RET_ADDR_BYTES as Nat)
                + (pushed_callee_bytes as Nat)
                + (frame_bytes as Nat))
                % (X64_STACK_ALIGN_BYTES as Nat))
                == 0
            && (frame_bytes <= X64_GUARD_MIN_BYTES || has_probe),
        Result::Err(_) => (pushed_callee_bytes % 8u32) != 0u32
            || (((X64_RET_ADDR_BYTES as Nat)
                + (pushed_callee_bytes as Nat)
                + (frame_bytes as Nat))
                % (X64_STACK_ALIGN_BYTES as Nat))
                != 0
            || (frame_bytes > X64_GUARD_MIN_BYTES && !has_probe),
    }
{
    if (pushed_callee_bytes % 8u32) != 0u32 {
        Result::Err(FrameErr::UnalignedPushes(pushed_callee_bytes))
    } else if (((X64_RET_ADDR_BYTES % X64_STACK_ALIGN_BYTES)
        + (pushed_callee_bytes % X64_STACK_ALIGN_BYTES)
        + (frame_bytes % X64_STACK_ALIGN_BYTES))
        % X64_STACK_ALIGN_BYTES)
        != 0u32
    {
        Result::Err(FrameErr::MisalignedCallStack {
            frame_bytes,
            pushed_callee_bytes,
        })
    } else if frame_bytes > X64_GUARD_MIN_BYTES && !has_probe {
        Result::Err(FrameErr::UnprobedLargeFrame {
            frame_bytes,
            guard_min: X64_GUARD_MIN_BYTES,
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
/// stack spills/locals, zero clobbered SysV callee-saved registers `rbx`/`rbp`/`r12-r15`).
pub fn is_frameless_leaf<Wo: Oracle, X: Exts>(
    fp: &FunArena<X64PhysD<Wo, X>>,
    callee_save: &X64CalleeSaveRecordX,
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
    let cs_regs: [u32; 6] = [REG_RBX, REG_RBP, REG_R12, REG_R13, REG_R14, REG_R15];
    for ci in 0usize..6usize {
        if callee_save.clobbered_mask.test(cs_regs[ci]) {
            return false;
        }
    }
    let blks = fp.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let blk = &blks[bi].1;
        for ai in 0usize..blk.body.len() {
            match &blk.body[ai].0 {
                Inst::Call(_, _) | Inst::CallInd(_, _) => return false,
                Inst::Op(X64PhysOpX::ProbeTouch(_), _) => return false,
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

/// Computes the complete `FrameLayout` for physical x86-64 function `fp`, enforcing 16-byte stack
/// alignment prior to `call`, frameless leaves, spill-slot reuse, callee-save packing, and
/// automatic probe flagging for `> 1024` B frames.
pub fn plan_frame_layout<Wo: Oracle, X: Exts>(
    fp: &FunArena<X64PhysD<Wo, X>>,
    mut callee_save: X64CalleeSaveRecordX,
    spills: &[SpillInterval],
    local_bytes: u32,
    outgoing_arg_bytes: u32,
    allow_probes: bool,
) -> (r: Result<FrameLayout, FrameErr>) with Alloc
    requires tree_entries_sorted(fp.blocks.view())
    ensures match r {
        Result::Ok(fl) => frame_layout_valid(&fl)
            && (fl.frame_bytes > X64_PROBE_THRESHOLD_BYTES ==> fl.needs_probe),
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
            pushed_callee_bytes: 0u32,
            outgoing_arg_bytes: 0u32,
            pushes_rbp: false,
            is_frameless_leaf: true,
            uses_red_zone: false,
            needs_probe: false,
            has_probe: false,
            callee_save,
            slots: Vec::new(),
        });
    }

    let mut slots: Vec<FrameSlot> = Vec::new();
    let mut cursor: u32 = 0u32;
    let mut next_slot_id: u32 = 0u32;

    // 1. Outgoing stacked call argument area at `[0, outgoing_arg_bytes)`.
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

    // 4. Prologue pushes: `push rbp` (frame pointer) plus clobbered SysV callee-saved GPRs.
    let mut pushed_callee_bytes: u32 = 8u32;
    callee_save.saved_mask.set(REG_RBP);
    callee_save.restored_mask.set(REG_RBP);
    let push_regs: [u32; 5] = [REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15];
    for pi in 0usize..5usize {
        let r = push_regs[pi];
        if callee_save.clobbered_mask.test(r) || callee_save.saved_mask.test(r) {
            callee_save.saved_mask.set(r);
            callee_save.restored_mask.set(r);
            pushed_callee_bytes = pushed_callee_bytes.wrapping_add(8u32);
        }
    }
    callee_save.save_slots = Vec::new();

    // 5. Align local subtraction to 8 bytes and satisfy SysV `(8 + pushed + frame_bytes) % 16 == 0`.
    let local_aligned8 = match align_up_slot_u32(cursor, 8u32) {
        Option::Some(a) => a,
        Option::None => return Result::Err(FrameErr::ExcessiveFrame(cursor)),
    };
    if local_aligned8 > (u32::MAX - 16u32) {
        return Result::Err(FrameErr::ExcessiveFrame(local_aligned8));
    }
    let frame_bytes = align_frame_for_call_16(local_aligned8, pushed_callee_bytes);
    let needs_probe = frame_bytes > X64_PROBE_THRESHOLD_BYTES;
    let has_probe = needs_probe && allow_probes;
    verify_frame_requires_probe(frame_bytes, pushed_callee_bytes, has_probe)?;

    // 6. Verify every assigned slot fits within `[0, frame_bytes)`.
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
        pushed_callee_bytes,
        outgoing_arg_bytes,
        pushes_rbp: true,
        is_frameless_leaf: false,
        uses_red_zone: false,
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
    requires (layout.pushed_callee_bytes as Nat) + (layout.frame_bytes as Nat) + 8 <= (u32::MAX as Nat)
    ensures entry.sym == sym
        && entry.frame_bytes == layout.total_stack_bytes()
        && entry.has_indirect_call == has_indirect_call
{
    FrameEntryX {
        sym,
        frame_bytes: layout.total_stack_bytes(),
        callees,
        has_indirect_call,
    }
}
