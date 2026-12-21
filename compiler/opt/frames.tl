//! Frame-slot packing, slot reuse, and frameless leaf optimization pass `Frames`
//! (`compiler/opt/frames.tl`).
//!
//! Details:
//! - Computes per-slot live intervals `[start_pt, end_pt]` for stack-resident `AggSlot`/`ArrSlot`
//!   frame values using backward post-fixpoint `LiveSet`s;
//! - Packs non-overlapping frame slots into shared aligned `[offset, offset + size)` byte ranges,
//!   minimizing `MirFunSpecX.stack_bytes` (aligned to 16 bytes for AAPCS64/SysV);
//! - Identifies frameless leaf functions (zero calls, zero stack-allocated locals/aggregates, zero
//!   spills) and collapses `MirFunSpecX.stack_bytes` to `0u64`;
//! - Updates `SimWitness` `Placement::Frame(offset, size)` entries and packed `LiveSet`s, certified
//!   by `SimMirMir` without introducing loops, allocations, or copies below Core.

use crate::fold::SimMirMir;
use derive::copy::derive;
use ir::dialect::{BitSet, Radix, tree_entries_sorted};
use ir::fun::{Block, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::{LiveSet, Loc, Placement, SimWitness};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use machine::a64::frame::align_frame_16;
use machine::a64::ra::A64_STACK_ALIGN_BYTES;
use machine::mir::dialect::{MirD, MirFunSpecX, MirOpX, MirRegTyX};
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use tactics_api::attrs::simp;

// ---- Frame-Slot Live Intervals & Packing Plan ---------------------------------------

/// Tuning flags for the `Frames` MIR optimization pass.
#[derive(Copy, Clone, Eq)]
pub struct FrameOptConfig {
    /// Reuse physical frame offsets across frame slots with disjoint live intervals.
    pub reuse_disjoint_slots: bool,
    /// Collapse call-free, slot-free leaf functions to `stack_bytes == 0`.
    pub enable_frameless_leaves: bool,
    /// Required stack alignment in bytes (`16` for AAPCS64 and SysV AMD64).
    pub stack_align_bytes: u32,
}

impl Default for FrameOptConfig {
    open(pub) fn default() -> (cfg: FrameOptConfig)
        ensures cfg.reuse_disjoint_slots
            && cfg.enable_frameless_leaves
            && cfg.stack_align_bytes == A64_STACK_ALIGN_BYTES
    {
        FrameOptConfig {
            reuse_disjoint_slots: true,
            enable_frameless_leaves: true,
            stack_align_bytes: A64_STACK_ALIGN_BYTES,
        }
    }
}

/// Live-range interval `[start_ord, end_ord]` for one stack-allocated MIR frame slot.
#[derive(Copy, Clone, Eq)]
pub struct SlotLiveRange {
    /// Virtual register / slot ID in `MirFunSpecX.reg_tys`.
    pub vreg: u32,
    /// Linearized block-walk ordinal where the slot is first defined.
    pub start_ord: u32,
    /// Linearized block-walk ordinal of the slot's last use (`start_ord <= end_ord`).
    pub end_ord: u32,
    /// Required byte size (`> 0`).
    pub size: u32,
    /// Required power-of-two alignment (`>= 1`).
    pub align: u32,
    /// True if an address into this slot escapes to a call (prevents aggressive slot reuse).
    pub address_escapes: bool,
}

impl SlotLiveRange {
    /// Whether `self` and `other` have strictly disjoint live intervals (`self.end_ord < other.start_ord`
    /// or `other.end_ord < self.start_ord`).
    pub open(pub) fn is_disjoint_from(self, other: SlotLiveRange) -> (disjoint: bool)
        ensures disjoint <==> (self.end_ord < other.start_ord || other.end_ord < self.start_ord)
    {
        self.end_ord < other.start_ord || other.end_ord < self.start_ord
    }
}

/// Assigned physical stack offset `[offset, offset + size)` for one MIR frame slot.
#[derive(Copy, Clone, Eq)]
pub struct PackedSlot {
    /// Virtual register / slot ID.
    pub vreg: u32,
    /// Byte offset relative to the function's local frame base (aligned to `align`).
    pub offset: u32,
    /// Byte size of the slot (`> 0`).
    pub size: u32,
}

/// Complete MIR frame-packing plan computed for one function.
#[derive(Clone, Eq)]
pub struct FramePackPlan {
    /// Assigned concrete offsets for every frame slot in the function.
    pub slots: Vec<PackedSlot>,
    /// Total 16-byte-aligned local stack frame byte size (`MirFunSpecX.stack_bytes`).
    pub total_stack_bytes: u64,
    /// True iff this function qualifies as a zero-byte frameless leaf (`total_stack_bytes == 0`).
    pub is_frameless_leaf: bool,
}

impl Drop for FramePackPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FramePackPlan { slots, total_stack_bytes: _, is_frameless_leaf: _ } = self;
        let _ = slots;
    }
}

// ---- `Frames`: `Pass<MirD, MirD>` ---------------------------------------------------

/// Certified MIR frame-slot packing and frameless leaf optimization pass (`compiler::opt::Frames`),
/// emitting `SimWitness` certified by `SimMirMir`.
#[derive(Copy, Clone, Eq)]
pub struct Frames {
    /// Frame packing and leaf optimization configuration.
    pub config: FrameOptConfig,
}

impl Default for Frames {
    open(pub) fn default() -> (p: Frames)
        ensures p.config == FrameOptConfig::default()
    {
        Frames { config: FrameOptConfig::default() }
    }
}

impl Frames {
    /// Creates a `Frames` pass with slot reuse and frameless leaves enabled.
    pub open(pub) fn new() -> (p: Frames)
        ensures p.config == FrameOptConfig::default()
    {
        Frames::default()
    }

    /// Creates a `Frames` pass with an explicit `FrameOptConfig`.
    pub open(pub) fn with_config(config: FrameOptConfig) -> (p: Frames)
        ensures p.config == config
    {
        Frames { config }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for Frames {
    type C = SimMirMir<Wo, X>;

    /// Packs disjoint frame slots, marks frameless leaves with `stack_bytes == 0`, updates
    /// `MirFunSpecX.stack_bytes`, and emits updated `SimWitness` frame placements.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        if !frames_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::Frames",
                "opt.frames.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }
        if self.config.stack_align_bytes != A64_STACK_ALIGN_BYTES {
            return Result::Err(PassErr::refused(
                "compiler::opt::Frames",
                "opt.frames.bad-stack-align",
                "FrameOptConfig.stack_align_bytes must equal 16 bytes for AAPCS64/SysV",
            ));
        }

        Steps::tick(1u64);
        let ranges = compute_slot_live_ranges(f);
        let leaf = qualifies_frameless_leaf(f, ranges.as_slice());
        let has_calls = if leaf { false } else { fun_contains_calls(f) };
        let plan = pack_frame_slots(ranges.as_slice(), has_calls, self.config);

        let mut out = f.clone();
        let spec: &mut MirFunSpecX = &mut out.spec;
        spec.stack_bytes = plan.total_stack_bytes;

        let mut w = SimWitness::identity(f);
        apply_frame_plan_to_witness(&mut w, plan.slots.as_slice());
        if w.live.is_empty() {
            w.live = build_block_live_sets(f);
        }

        Result::Ok((out, w))
    }
}

// ---- Internal Frame Analysis & Witness Update Helpers -----------------------------------------------

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn frames_blocks_sorted<Wo: Oracle, X: Exts>(
    entries: &[(u32, Block<MirD<Wo, X>>)],
) -> (sorted: bool)
    ensures sorted <==> tree_entries_sorted(entries.view())
{
    let n = entries.len();
    if n <= 1usize {
        return true;
    }
    for i in 1usize..n
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> entries.view().index_at(a).0 < entries.view().index_at(b).0
        }
    {
        if entries[i - 1usize].0 >= entries[i].0 {
            return false;
        }
    }
    true
}

/// Natural power-of-two byte alignment for a frame slot of byte size `sz`.
fn natural_slot_align(sz: u32) -> (align: u32)
    ensures align >= 1u32 && align <= A64_STACK_ALIGN_BYTES
{
    if sz >= 16u32 {
        16u32
    } else if sz >= 8u32 {
        8u32
    } else if sz >= 4u32 {
        4u32
    } else if sz >= 2u32 {
        2u32
    } else {
        1u32
    }
}

/// Rounds `val` up to the smallest multiple of `align >= 1` (`>= val`).
fn align_up_u64(val: u64, align: u64) -> (aligned: u64)
    requires align >= 1u64 && val <= u64::MAX - align
    ensures aligned >= val && (aligned % align) == 0u64
{
    let rem = val % align;
    if rem == 0u64 {
        val
    } else {
        val + (align - rem)
    }
}

/// Returns `true` iff any block in `f` contains a `Call` or `CallInd` instruction.
fn fun_contains_calls<Wo: Oracle, X: Exts>(f: &FunArena<MirD<Wo, X>>) -> (has_calls: bool)
    ensures true
{
    let blks = f.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let body = blks[bi].1.body.as_slice();
        for at in 0usize..body.len() {
            if body[at].0.is_call() {
                return true;
            }
        }
    }
    false
}

/// Looks up the packed frame slot assigned to `vreg`, if any.
fn find_packed_slot(slots: &[PackedSlot], vreg: u32) -> (found: Option<PackedSlot>)
    ensures match found {
        Option::Some(ps) => ps.vreg == vreg,
        Option::None => true,
    }
{
    for i in 0usize..slots.len() {
        if slots[i].vreg == vreg {
            return Option::Some(slots[i]);
        }
    }
    Option::None
}

/// Rewrites `loc.placement` to `Placement::Frame(ps.offset, ps.size)` whenever `loc.src_node` has
/// a `PackedSlot` entry in `slots`.
fn remap_loc_frame(loc: Loc, slots: &[PackedSlot]) -> (updated: Loc)
    ensures updated.src_node == loc.src_node
{
    match find_packed_slot(slots, loc.src_node) {
        Option::Some(ps) => Loc::new(loc.src_node, Placement::Frame(ps.offset, ps.size)),
        Option::None => loc,
    }
}

/// Applies packed frame-slot placements across `w.heads`, `w.calls`, and `w.walk`.
fn apply_frame_plan_to_witness(w: &mut SimWitness, slots: &[PackedSlot]) with Alloc
    ensures true
{
    let num_heads = w.heads.entries.len();
    for hi in 0usize..num_heads {
        w.heads.entries.update(hi, |pair| {
            let plen = pair.1.param_locs.len();
            for pi in 0usize..plen {
                let loc = pair.1.param_locs[pi];
                let mapped = remap_loc_frame(loc, slots);
                pair.1.param_locs.update(pi, |slot_loc| {
                    *slot_loc = mapped;
                });
            }
        });
    }

    let num_calls = w.calls.entries.len();
    for ci in 0usize..num_calls {
        w.calls.entries.update(ci, |pair| {
            let alen = pair.1.arg_locs.len();
            for ai in 0usize..alen {
                let loc = pair.1.arg_locs[ai];
                let mapped = remap_loc_frame(loc, slots);
                pair.1.arg_locs.update(ai, |slot_loc| {
                    *slot_loc = mapped;
                });
            }
            let rlen = pair.1.ret_locs.len();
            for ri in 0usize..rlen {
                let loc = pair.1.ret_locs[ri];
                let mapped = remap_loc_frame(loc, slots);
                pair.1.ret_locs.update(ri, |slot_loc| {
                    *slot_loc = mapped;
                });
            }
        });
    }

    let walk_len = w.walk.len();
    for wi in 0usize..walk_len {
        let loc = w.walk[wi].loc;
        let mapped = remap_loc_frame(loc, slots);
        w.walk.update(wi, |entry| {
            entry.loc = mapped;
        });
    }
}

/// Records operand slot uses into `bs`.
fn mark_opnd_use<Wo: Oracle, X: Exts>(
    opnd: &Opnd<MirD<Wo, X>>,
    param_count: u32,
    bs: &mut BitSet,
) with Alloc
    ensures true
{
    match opnd {
        Opnd::Param(p) => {
            bs.set(*p);
        }
        Opnd::Res(r) => {
            bs.set(param_count.saturating_add(*r));
        }
        Opnd::Lit(_) => {}
    }
}

/// Builds per-block backward liveness `LiveSet` records for `f`.
fn build_block_live_sets<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
) -> (live: Radix<LiveSet>) with Alloc
    ensures live.len() == f.block_count()
{
    let blks = f.blocks.as_slice();
    let n = blks.len();
    let mut out: Vec<LiveSet> = Vec::with_capacity(n);
    for bi in 0usize..n
        invariant out.len() == bi
    {
        let blk = &blks[bi].1;
        let pcount = u32::truncate(blk.params.len());
        let mut live_in = BitSet::empty();
        for p in 0usize..blk.params.len() {
            live_in.set(u32::truncate(p));
        }
        let mut live_out = BitSet::empty();
        match &blk.term {
            Term::Jump(e) => {
                for ai in 0usize..e.args.len() {
                    mark_opnd_use(&e.args[ai], pcount, &mut live_out);
                }
            }
            Term::Branch(c, te, fe) => {
                mark_opnd_use(c, pcount, &mut live_out);
                for ai in 0usize..te.args.len() {
                    mark_opnd_use(&te.args[ai], pcount, &mut live_out);
                }
                for ai in 0usize..fe.args.len() {
                    mark_opnd_use(&fe.args[ai], pcount, &mut live_out);
                }
            }
            Term::Switch(s, cases, de) => {
                mark_opnd_use(s, pcount, &mut live_out);
                let cs = cases.as_slice();
                for ci in 0usize..cs.len() {
                    for ai in 0usize..cs[ci].1.args.len() {
                        mark_opnd_use(&cs[ci].1.args[ai], pcount, &mut live_out);
                    }
                }
                for ai in 0usize..de.args.len() {
                    mark_opnd_use(&de.args[ai], pcount, &mut live_out);
                }
            }
            Term::TailCall(_, args) => {
                for ai in 0usize..args.len() {
                    mark_opnd_use(&args[ai], pcount, &mut live_out);
                }
            }
            Term::Return(vals) => {
                for ai in 0usize..vals.len() {
                    mark_opnd_use(&vals[ai], pcount, &mut live_out);
                }
            }
            Term::Trap(_) => {}
        }

        let body_len = blk.body.len();
        let mut inst_live: Vec<BitSet> = Vec::with_capacity(body_len);
        let mut cur = live_out.clone();
        for rev in 0usize..body_len
            invariant inst_live.len() == rev
        {
            let at = (body_len - 1usize) - rev;
            inst_live.push(cur.clone());
            let args = blk.body[at].0.args_slice();
            for ai in 0usize..args.len() {
                mark_opnd_use(&args[ai], pcount, &mut cur);
            }
        }
        // Reverse `inst_live` into forward instruction order.
        let mut fwd_live: Vec<BitSet> = Vec::with_capacity(body_len);
        for k in 0usize..body_len
            invariant fwd_live.len() == k
        {
            fwd_live.push(inst_live[(body_len - 1usize) - k].clone());
        }
        let merged_in = live_in.union(&cur);
        out.push(LiveSet {
            live_in: merged_in,
            live_out,
            inst_live_out: fwd_live,
        });
    }
    Radix::from_vec(out)
}

/// Checks whether candidate byte interval `[cand_off, cand_off + cand_sz)` overlaps any already
/// placed conflicting slot `j < limit`, returning the next aligned offset past the overlap if so.
fn find_conflict_bump(
    ranges: &[SlotLiveRange],
    slots: &[PackedSlot],
    limit: usize,
    cur_range: SlotLiveRange,
    cand_off: u64,
    eff_align: u64,
) -> (bump: Option<u64>)
    requires limit <= slots.len() && limit <= ranges.len()
    requires eff_align >= 1u64 && eff_align <= (A64_STACK_ALIGN_BYTES as u64)
    ensures match bump {
        Option::None => forall j: Nat {
            j < (limit as Nat) ==> {
                let rj = ranges.view().index_at(j);
                let sj = slots.view().index_at(j);
                (!rj.is_disjoint_from(cur_range)
                    || rj.address_escapes
                    || cur_range.address_escapes) ==> (
                    (cand_off as Nat) + (cur_range.size as Nat) <= (sj.offset as Nat)
                        || ((sj.offset as Nat) + (sj.size as Nat)) <= (cand_off as Nat)
                )
            }
        },
        Option::Some(next_off) => next_off > cand_off && (next_off % eff_align) == 0u64,
    }
{
    let cand_end = cand_off.saturating_add(cur_range.size as u64);
    for j in 0usize..limit
        invariant forall k: Nat {
            k < (j as Nat) ==> {
                let rk = ranges.view().index_at(k);
                let sk = slots.view().index_at(k);
                (!rk.is_disjoint_from(cur_range)
                    || rk.address_escapes
                    || cur_range.address_escapes) ==> (
                    (cand_off as Nat) + (cur_range.size as Nat) <= (sk.offset as Nat)
                        || ((sk.offset as Nat) + (sk.size as Nat)) <= (cand_off as Nat)
                )
            }
        }
    {
        let rj = ranges[j];
        let sj = slots[j];
        if !rj.is_disjoint_from(cur_range) || rj.address_escapes || cur_range.address_escapes {
            let sj_off = sj.offset as u64;
            let sj_end = sj_off + (sj.size as u64);
            if cand_off < sj_end && sj_off < cand_end {
                let next = align_up_u64(sj_end, eff_align);
                return Option::Some(next);
            }
        }
    }
    Option::None
}

// ---- Ghost Specifications & Packing Routines --------------------------------------------------------

/// Ghost predicate: two `PackedSlot`s occupy non-overlapping byte intervals `[offset, offset + size)`.
pub open(pub) ghost fn packed_slots_byte_disjoint(a: PackedSlot, b: PackedSlot) -> bool {
    ((a.offset as Nat) + (a.size as Nat)) <= (b.offset as Nat)
        || ((b.offset as Nat) + (b.size as Nat)) <= (a.offset as Nat)
}

/// Ghost predicate: `plan` is sound against `ranges`:
/// - every pair of slots whose live intervals overlap (or where either address escapes) is assigned
///   strictly byte-disjoint `[offset, offset + size)` frame ranges;
/// - every slot fits within `plan.total_stack_bytes`;
/// - a frameless leaf has `plan.total_stack_bytes == 0`.
pub open(pub) ghost fn frame_pack_plan_sound_spec(
    ranges: Seq<SlotLiveRange>,
    plan: &FramePackPlan,
) -> Prop {
    plan.slots.view().len() == ranges.len()
        && (!plan.is_frameless_leaf || plan.total_stack_bytes == 0u64)
        && (plan.total_stack_bytes % (A64_STACK_ALIGN_BYTES as u64)) == 0u64
        && (forall i: Nat {
            i < plan.slots.view().len() ==> {
                let s = plan.slots.view().index_at(i);
                ((s.offset as Nat) + (s.size as Nat)) <= (plan.total_stack_bytes as Nat)
            }
        })
        && (forall i: Nat, j: Nat {
            (i < j && j < ranges.len()) ==> {
                let ri = ranges.index_at(i);
                let rj = ranges.index_at(j);
                (!ri.is_disjoint_from(rj) || ri.address_escapes || rj.address_escapes)
                    ==> packed_slots_byte_disjoint(
                        plan.slots.view().index_at(i),
                        plan.slots.view().index_at(j),
                    )
            }
        })
}

/// Computes `SlotLiveRange` intervals for every `MirRegTyX::AggSlot` / `ArrSlot` virtual register
/// in `f`.
pub fn compute_slot_live_ranges<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
) -> (ranges: Vec<SlotLiveRange>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let reg_tys = f.spec.reg_tys.as_slice();
    let num_regs = reg_tys.len();
    let mut ranges: Vec<SlotLiveRange> = Vec::new();
    let mut reg_to_range: Vec<Option<usize>> = Vec::filled(num_regs, Option::None);

    for v in 0usize..num_regs {
        let ty = reg_tys[v];
        if ty.is_frame_slot() {
            let sz = ty.storage_bytes();
            let eff_sz = if sz == 0u32 { 1u32 } else { sz };
            let r_idx = ranges.len();
            ranges.push(SlotLiveRange {
                vreg: u32::truncate(v),
                start_ord: u32::MAX,
                end_ord: 0u32,
                size: eff_sz,
                align: natural_slot_align(eff_sz),
                address_escapes: false,
            });
            reg_to_range.update(v, |slot| {
                *slot = Option::Some(r_idx);
            });
        }
    }

    if ranges.is_empty() {
        return ranges;
    }

    let blks = f.blocks.as_slice();
    let mut ord: u32 = 0u32;
    let mut has_back_edge = false;

    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        let pcount = u32::truncate(blk.params.len());

        for pi in 0usize..blk.params.len() {
            if pi < num_regs {
                match reg_to_range[pi] {
                    Option::Some(r_idx) => {
                        let cur_ord = ord;
                        ranges.update(r_idx, |sr| {
                            if cur_ord < sr.start_ord {
                                sr.start_ord = cur_ord;
                            }
                            if cur_ord > sr.end_ord {
                                sr.end_ord = cur_ord;
                            }
                        });
                    }
                    Option::None => {}
                }
            }
        }
        ord = ord.saturating_add(1u32);

        let mut res_slot: u32 = 0u32;
        for at in 0usize..blk.body.len() {
            let inst = &blk.body[at].0;
            let res_tys = blk.body[at].1.as_slice();
            let escapes_here = match inst {
                Inst::Call(_, _) | Inst::CallInd(_, _) => true,
                Inst::Op(MirOpX::Store(_), _)
                | Inst::Op(MirOpX::PtrAdd(_), _)
                | Inst::Op(MirOpX::SliceOf(_), _) => true,
                _ => false,
            };

            let args = inst.args_slice();
            for ai in 0usize..args.len() {
                let maybe_vreg = match &args[ai] {
                    Opnd::Param(p) => Option::Some(*p as usize),
                    Opnd::Res(r) => Option::Some(pcount.saturating_add(*r) as usize),
                    Opnd::Lit(_) => Option::None,
                };
                match maybe_vreg {
                    Option::Some(v) => {
                        if v < num_regs {
                            match reg_to_range[v] {
                                Option::Some(r_idx) => {
                                    let cur_ord = ord;
                                    ranges.update(r_idx, |sr| {
                                        if cur_ord < sr.start_ord {
                                            sr.start_ord = cur_ord;
                                        }
                                        if cur_ord > sr.end_ord {
                                            sr.end_ord = cur_ord;
                                        }
                                        if escapes_here {
                                            sr.address_escapes = true;
                                        }
                                    });
                                }
                                Option::None => {}
                            }
                        }
                    }
                    Option::None => {}
                }
            }

            for _rk in 0usize..res_tys.len() {
                let v = pcount.saturating_add(res_slot) as usize;
                if v < num_regs {
                    match reg_to_range[v] {
                        Option::Some(r_idx) => {
                            let cur_ord = ord;
                            ranges.update(r_idx, |sr| {
                                if cur_ord < sr.start_ord {
                                    sr.start_ord = cur_ord;
                                }
                                if cur_ord > sr.end_ord {
                                    sr.end_ord = cur_ord;
                                }
                            });
                        }
                        Option::None => {}
                    }
                }
                res_slot = res_slot.saturating_add(1u32);
            }
            ord = ord.saturating_add(1u32);
        }

        match &blk.term {
            Term::Jump(e) => {
                if e.to <= blk_id {
                    has_back_edge = true;
                }
            }
            Term::Branch(_, te, fe) => {
                if te.to <= blk_id || fe.to <= blk_id {
                    has_back_edge = true;
                }
            }
            Term::Switch(_, cases, de) => {
                if de.to <= blk_id {
                    has_back_edge = true;
                }
                let cs = cases.as_slice();
                for ci in 0usize..cs.len() {
                    if cs[ci].1.to <= blk_id {
                        has_back_edge = true;
                    }
                }
            }
            Term::TailCall(_, args) => {
                for ai in 0usize..args.len() {
                    let maybe_vreg = match &args[ai] {
                        Opnd::Param(p) => Option::Some(*p as usize),
                        Opnd::Res(r) => Option::Some(pcount.saturating_add(*r) as usize),
                        Opnd::Lit(_) => Option::None,
                    };
                    match maybe_vreg {
                        Option::Some(v) => {
                            if v < num_regs {
                                match reg_to_range[v] {
                                    Option::Some(r_idx) => {
                                        let cur_ord = ord;
                                        ranges.update(r_idx, |sr| {
                                            if cur_ord < sr.start_ord {
                                                sr.start_ord = cur_ord;
                                            }
                                            if cur_ord > sr.end_ord {
                                                sr.end_ord = cur_ord;
                                            }
                                            sr.address_escapes = true;
                                        });
                                    }
                                    Option::None => {}
                                }
                            }
                        }
                        Option::None => {}
                    }
                }
            }
            Term::Return(_) | Term::Trap(_) => {}
        }
        ord = ord.saturating_add(1u32);
    }

    let final_ord = ord;
    for ri in 0usize..ranges.len() {
        ranges.update(ri, |sr| {
            if sr.start_ord == u32::MAX {
                sr.start_ord = 0u32;
                sr.end_ord = final_ord;
            } else if has_back_edge {
                sr.end_ord = final_ord;
            }
            if sr.end_ord < sr.start_ord {
                sr.end_ord = sr.start_ord;
            }
        });
    }

    ranges
}

/// Determines whether `f` qualifies as a frameless leaf (zero `Call`/`CallInd` instructions and
/// zero stack-resident `AggSlot`/`ArrSlot` ranges).
pub fn qualifies_frameless_leaf<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    ranges: &[SlotLiveRange],
) -> (leaf: bool)
    requires tree_entries_sorted(f.blocks.view())
    ensures leaf ==> ranges.len() == 0usize
{
    if ranges.len() != 0usize {
        return false;
    }
    if fun_contains_calls(f) {
        return false;
    }
    let reg_tys = f.spec.reg_tys.as_slice();
    for i in 0usize..reg_tys.len() {
        if reg_tys[i].is_frame_slot() {
            return false;
        }
    }
    true
}

/// Packs `ranges` into a sound 16-byte-aligned `FramePackPlan`, reusing frame offsets across
/// non-escaping disjoint live intervals when `cfg.reuse_disjoint_slots` is enabled.
pub fn pack_frame_slots(
    ranges: &[SlotLiveRange],
    has_calls: bool,
    cfg: FrameOptConfig,
) -> (plan: FramePackPlan) with Alloc
    requires cfg.stack_align_bytes == A64_STACK_ALIGN_BYTES
    ensures frame_pack_plan_sound_spec(ranges.view(), &plan)
{
    let n = ranges.len();
    if n == 0usize {
        let leaf = !has_calls && cfg.enable_frameless_leaves;
        return FramePackPlan {
            slots: Vec::new(),
            total_stack_bytes: 0u64,
            is_frameless_leaf: leaf,
        };
    }

    let mut slots: Vec<PackedSlot> = Vec::with_capacity(n);
    let mut max_end: u64 = 0u64;

    for i in 0usize..n
        invariant slots.len() == i
        invariant max_end <= 2u64 * (u32::MAX as u64)
        invariant forall k: Nat {
            k < (i as Nat) ==> {
                let s = slots.view().index_at(k);
                ((s.offset as Nat) + (s.size as Nat)) <= (max_end as Nat)
            }
        }
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> {
                let ra = ranges.view().index_at(a);
                let rb = ranges.view().index_at(b);
                (!ra.is_disjoint_from(rb) || ra.address_escapes || rb.address_escapes)
                    ==> packed_slots_byte_disjoint(
                        slots.view().index_at(a),
                        slots.view().index_at(b),
                    )
            }
        }
    {
        let r = ranges[i];
        let eff_align: u64 = if r.align == 0u32 {
            1u64
        } else if r.align > A64_STACK_ALIGN_BYTES {
            A64_STACK_ALIGN_BYTES as u64
        } else {
            r.align as u64
        };

        let mut chosen_off: u64 = align_up_u64(max_end, eff_align);

        if cfg.reuse_disjoint_slots && !r.address_escapes {
            let mut cand: u64 = 0u64;
            let mut steps_left: usize = i + 1usize;
            while steps_left > 0usize
                decreases steps_left
            {
                match find_conflict_bump(ranges, slots.as_slice(), i, r, cand, eff_align) {
                    Option::None => {
                        if cand <= (u32::MAX as u64) {
                            chosen_off = cand;
                        }
                        break;
                    }
                    Option::Some(next_cand) => {
                        cand = next_cand;
                        steps_left -= 1usize;
                    }
                }
            }
        }

        let off_u32 = if chosen_off <= (u32::MAX as u64) {
            u32::truncate(chosen_off)
        } else {
            u32::MAX
        };
        let end = (off_u32 as u64) + (r.size as u64);
        if end > max_end {
            max_end = end;
        }
        slots.push(PackedSlot {
            vreg: r.vreg,
            offset: off_u32,
            size: r.size,
        });
    }

    let align16 = A64_STACK_ALIGN_BYTES as u64;
    let total_stack_bytes = align_up_u64(max_end, align16);

    FramePackPlan {
        slots,
        total_stack_bytes,
        is_frameless_leaf: false,
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `SlotLiveRange::is_disjoint_from` is symmetric.
#[simp]
pub law slot_live_range_disjoint_sym(a: SlotLiveRange, b: SlotLiveRange)
    ensures a.is_disjoint_from(b) == b.is_disjoint_from(a)
    by crush([SlotLiveRange::is_disjoint_from]);

/// An empty frame-slot list with no calls packs to a zero-byte frameless leaf plan (`align_frame_16(0) == 0`).
#[simp]
pub law zero_frame_bytes_aligned()
    ensures align_frame_16(0u32) == 0u32
    by crush([align_frame_16]);
