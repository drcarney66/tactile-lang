//! Core->MIR `SimWitness` builder with packed `RegionFacts`, store kill masks, and post-fixpoint
//! `LiveSet` computation (`compiler/lower/witness.tl`).
//!
//! Produces `ir::witness::SimWitness` records certified by `machine::mir::sym::SimCoreMir`:
//! - Records per-target-block `HeadMap`s (preserving Core loop-head `is_cut` bits for forward
//!   progress) in strictly-sorted `SimWitness.heads`;
//! - Records target-to-source `CallMap`s in strictly-sorted `SimWitness.calls` keyed by `Pt::pack`;
//! - Emits sequential value-numbered `WalkEntry` records paired with `Loc` placements
//!   (`Placement::{Reg, Frame, Slice, Region, Erased}`) via `machine::mir::locs::LocEncoder`;
//! - Tracks linear token regions, sub-regions, `Freeze`/`SliceOf`/`Thaw`, and per-store kill masks
//!   via `machine::mir::locs::{RegionTable, BlockRegionEncoder}` into `SimWitness.regions`;
//! - Computes backward dataflow `LiveSet`s and verifies post-fixpoint closure before emitting
//!   `SimWitness.live`.

use ir::dialect::{BitSet, CoreDX, Pt, Radix, tree_entries_sorted};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::PassErr;
use ir::witness::{
    CallMap, FactUse, HeadMap, LiveSet, Loc, Placement, RegionFacts, SimWitness, SymOp, WalkEntry,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use machine::mir::dialect::MirRegTyX;
use machine::mir::footprint::CalleeFootprint;
use machine::mir::locs::{
    BlockRegionEncoder, LocEncodeErr, LocEncoder, RegionId, RegionTable,
};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::mem::replace;
use tactics_api::attrs::simp;

// ---- Core->MIR Witness Builder State ----------------------------------------------------------------

/// Stateful builder assembling a complete `ir::witness::SimWitness` for one Core->MIR function.
pub struct CoreMirWitnessBuilder {
    /// Underlying `SimWitness` (`heads`, `calls`, `walk`, `facts`, `regions`, `live`).
    pub witness: SimWitness,
    /// Per-function tracked frame-slot and linear-token regions (`Freeze`/`Thaw`/sub-regions).
    pub region_table: RegionTable,
    /// Source-node to MIR `Placement` and `MirRegTyX` encoder.
    pub loc_encoder: LocEncoder,
    /// Active block's packed region-fact and store-kill-mask encoder (present while lowering a block).
    pub active_block: Option<BlockRegionEncoder>,
    /// Count of finalized blocks pushed into `witness.regions`.
    pub finalized_blocks: usize,
}

impl Drop for CoreMirWitnessBuilder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoreMirWitnessBuilder {
            witness,
            region_table,
            loc_encoder,
            active_block,
            finalized_blocks: _,
        } = self;
        let _ = (witness, region_table, loc_encoder, active_block);
    }
}

impl CoreMirWitnessBuilder {
    /// Constructs a fresh `CoreMirWitnessBuilder` with empty maps and zero finalized blocks.
    pub fn new() -> (b: CoreMirWitnessBuilder)
        ensures b.witness.walk_len() == 0usize
            && b.witness.fact_count() == 0usize
            && b.witness.heads.view().len() == 0
            && b.witness.regions.view().len() == 0
            && b.witness.live.view().len() == 0
            && b.finalized_blocks == 0usize
            && tree_entries_sorted(b.witness.heads.view())
            && tree_entries_sorted(b.witness.calls.view())
    {
        CoreMirWitnessBuilder {
            witness: SimWitness::empty(),
            region_table: RegionTable::new(),
            loc_encoder: LocEncoder::new(),
            active_block: Option::None,
            finalized_blocks: 0usize,
        }
    }

    /// Begins lowering target block `tgt_blk`, recording its `HeadMap` and initializing its
    /// `BlockRegionEncoder` from `entry_mask`.
    pub fn begin_block(
        &mut self,
        tgt_blk: u32,
        head: HeadMap,
        entry_mask: BitSet,
    ) with Alloc
        requires tree_entries_sorted(self.witness.heads.view())
        ensures tree_entries_sorted(self.witness.heads.view())
        ensures self.active_block.is_some()
    {
        let _ = self.witness.set_head(tgt_blk, head);
        self.active_block = Option::Some(BlockRegionEncoder::start(entry_mask));
    }

    /// Appends one value-numbered `WalkEntry` to `self.witness.walk` in target block walk order.
    pub fn push_walk(&mut self, op: SymOp, args: Vec<u32>, loc: Loc) with Alloc
        ensures self.witness.walk_len() == old(self).witness.walk_len() + 1usize
    {
        let entry = WalkEntry {
            op,
            args,
            loc,
            rule: Option::None,
        };
        self.witness.walk.push(entry);
    }

    /// Appends a cited `FactUse` for an elided runtime check (`Chk`/`Narrow`/`Index`/`Update`/`Trap`).
    pub fn cite_notrap(&mut self, fact: FactUse) with Alloc
        ensures self.witness.fact_count() == old(self).witness.fact_count() + 1usize
    {
        self.witness.cite_fact(fact);
    }

    /// Records a target-to-source `CallMap` and trims active `RegionFacts` by `callee_fp.write_mask`
    /// (`mask \ callee.footprint`).
    pub fn record_call(
        &mut self,
        call: CallMap,
        callee_fp: &CalleeFootprint,
    ) with Alloc
        requires tree_entries_sorted(self.witness.calls.view())
        ensures tree_entries_sorted(self.witness.calls.view())
    {
        let _ = self.witness.record_call(call);
        match replace(&mut self.active_block, Option::None) {
            Option::Some(mut enc) => {
                enc.active_mask = callee_fp.surviving_facts(&enc.active_mask);
                self.active_block = Option::Some(enc);
            }
            Option::None => {}
        }
    }

    /// Verifies and records a memory load from `region` against the active block's `RegionFacts`.
    pub fn check_region_load(&self, region: RegionId) -> (res: Result<(), LocEncodeErr>)
        requires self.active_block.is_some()
        ensures true
    {
        match &self.active_block {
            Option::Some(enc) => enc.check_load(region),
            Option::None => Result::Err(LocEncodeErr::LoadMissingRegionFact { region }),
        }
    }

    /// Computes the packed store kill mask for writing `target_region`, checks it against
    /// `live_after` (from the backward post-fixpoint `LiveSet`), and appends the mask to the active
    /// block's `RegionFacts.store_kills`.
    pub fn record_region_store(
        &mut self,
        target_region: RegionId,
        live_after: &BitSet,
    ) -> (res: Result<BitSet, LocEncodeErr>) with Alloc
        requires self.active_block.is_some()
        ensures match res {
            Result::Ok(km) => km.test(target_region.bit()),
            Result::Err(_) => true,
        }
    {
        let km = self.region_table.kill_mask_for_store(target_region)?;
        match replace(&mut self.active_block, Option::None) {
            Option::Some(mut enc) => {
                let st_res = enc.record_store(Option::Some(target_region), km.clone(), live_after);
                self.active_block = Option::Some(enc);
                match st_res {
                    Result::Ok(()) => Result::Ok(km),
                    Result::Err(e) => Result::Err(e),
                }
            }
            Option::None => Result::Err(LocEncodeErr::LoadMissingRegionFact {
                region: target_region,
            }),
        }
    }

    /// Finalizes the active block's `BlockRegionEncoder`, pushing its packed `RegionFacts` into
    /// `self.witness.regions`.
    pub fn end_block(&mut self) -> (res: Result<usize, PassErr>) with Alloc
        requires self.active_block.is_some()
        ensures self.active_block.is_none()
    {
        match replace(&mut self.active_block, Option::None) {
            Option::Some(enc) => {
                let rf = enc.finish();
                if self.witness.regions.len() >= usize::MAX {
                    return Result::Err(PassErr::refused(
                        "compiler::lower::witness",
                        "regions-capacity-overflow",
                        "SimWitness.regions exceeded usize::MAX entries",
                    ));
                }
                let idx = self.witness.push_regions(rf);
                self.finalized_blocks = self.finalized_blocks.saturating_add(1usize);
                Result::Ok(idx)
            }
            Option::None => Result::Err(PassErr::refused(
                "compiler::lower::witness",
                "no-active-block",
                "end_block called with no active block encoder",
            )),
        }
    }

    /// Attaches verified backward post-fixpoint `live_sets` and returns the sealed `SimWitness`.
    pub fn finish(
        mut self,
        live_sets: Radix<LiveSet>,
    ) -> (res: Result<SimWitness, PassErr>) with Alloc
        requires self.active_block.is_none()
        requires tree_entries_sorted(self.witness.heads.view())
        requires tree_entries_sorted(self.witness.calls.view())
        ensures match res {
            Result::Ok(w) => tree_entries_sorted(w.heads.view())
                && tree_entries_sorted(w.calls.view())
                && w.live.len() == live_sets.len(),
            Result::Err(_) => true,
        }
    {
        let CoreMirWitnessBuilder {
            mut witness,
            region_table,
            loc_encoder,
            active_block,
            finalized_blocks: _,
        } = self;
        let _ = (region_table, loc_encoder, active_block);
        witness.live = live_sets;
        Result::Ok(witness)
    }
}

// ---- Backward Post-Fixpoint `LiveSet` Computation & Ghost Specs -------------------------------------

/// Ghost predicate: `w` satisfies the sorted-tree and per-block coverage invariants expected by
/// `Sim<CoreMir>` (`heads` and `calls` strictly sorted; `regions` and `live` cover all `num_blocks`).
pub open(pub) ghost fn core_mir_witness_wf_spec(w: &SimWitness, num_blocks: Nat) -> Prop {
    tree_entries_sorted(w.heads.view())
        && tree_entries_sorted(w.calls.view())
        && w.heads.view().len() == num_blocks
        && w.regions.view().len() == num_blocks
        && w.live.view().len() == num_blocks
}

/// Maps a block-local operand to its dense slot bit (`Param(k) -> k`, `Res(r) -> param_cnt + r`).
fn opnd_slot_bit(opnd: &Opnd<CoreDX>, param_cnt: u32) -> Option<u32> {
    match opnd {
        Opnd::Param(k) => Option::Some(*k),
        Opnd::Res(r) => param_cnt.checked_add(*r),
        Opnd::Lit(_) => Option::None,
    }
}

/// Records all operand slot bits of `opnds` into `dst`.
fn add_opnds_to_bitset(dst: &mut BitSet, opnds: &[Opnd<CoreDX>], param_cnt: u32) with Alloc {
    for i in 0usize..opnds.len() {
        match opnd_slot_bit(&opnds[i], param_cnt) {
            Option::Some(bit) => dst.set(bit),
            Option::None => {}
        }
    }
}

/// Records all operand slot bits used by instruction `inst` into `dst`.
fn add_inst_uses_to_bitset(dst: &mut BitSet, inst: &Inst<CoreDX>, param_cnt: u32) with Alloc {
    match inst {
        Inst::Op(_, args) => add_opnds_to_bitset(dst, args.as_slice(), param_cnt),
        Inst::Call(_, args) => add_opnds_to_bitset(dst, args.as_slice(), param_cnt),
        Inst::CallInd(target, args) => {
            match opnd_slot_bit(target, param_cnt) {
                Option::Some(bit) => dst.set(bit),
                Option::None => {}
            }
            add_opnds_to_bitset(dst, args.as_slice(), param_cnt);
        }
    }
}

/// Records all operand slot bits used by terminator `term` into `dst`.
fn add_term_uses_to_bitset(dst: &mut BitSet, term: &Term<CoreDX>, param_cnt: u32) with Alloc {
    match term {
        Term::Jump(e) => add_opnds_to_bitset(dst, e.args.as_slice(), param_cnt),
        Term::Branch(cond, t_e, f_e) => {
            match opnd_slot_bit(cond, param_cnt) {
                Option::Some(bit) => dst.set(bit),
                Option::None => {}
            }
            add_opnds_to_bitset(dst, t_e.args.as_slice(), param_cnt);
            add_opnds_to_bitset(dst, f_e.args.as_slice(), param_cnt);
        }
        Term::Switch(scrut, cases, def_e) => {
            match opnd_slot_bit(scrut, param_cnt) {
                Option::Some(bit) => dst.set(bit),
                Option::None => {}
            }
            let cs = cases.as_slice();
            for ci in 0usize..cs.len() {
                add_opnds_to_bitset(dst, cs[ci].1.args.as_slice(), param_cnt);
            }
            add_opnds_to_bitset(dst, def_e.args.as_slice(), param_cnt);
        }
        Term::TailCall(_, args) => add_opnds_to_bitset(dst, args.as_slice(), param_cnt),
        Term::Return(vals) => add_opnds_to_bitset(dst, vals.as_slice(), param_cnt),
        Term::Trap(_) => {}
    }
}

/// Binary-searches sorted `blocks` for `blk_id`, returning its dense index in `0..blocks.len()`.
fn find_block_dense_idx(blocks: &[(u32, Block<CoreDX>)], blk_id: u32) -> Option<usize> {
    let mut lo: usize = 0usize;
    let mut hi: usize = blocks.len();
    while lo < hi
        invariant lo <= hi && hi <= blocks.len()
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        let k = blocks[mid].0;
        if k == blk_id {
            return Option::Some(mid);
        } else if k < blk_id {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    Option::None
}

/// Checks whether every bit set in `a` is also set in `b` (`a <= b`), with zero allocation.
fn bitset_is_subset(a: &BitSet, b: &BitSet) -> bool {
    for i in 0usize..a.limbs.len() {
        let aw = a.limbs[i];
        if aw != 0u64 {
            let bw: u64 = match b.limbs.get(i) {
                Option::Some(w) => *w,
                Option::None => 0u64,
            };
            if (aw & !bw) != 0u64 {
                return false;
            }
        }
    }
    true
}

/// Clears the half-open bit range `[lo_bit, hi_bit)` from `bs` in place.
fn clear_bit_range(bs: &mut BitSet, lo_bit: u32, hi_bit: u32) {
    let mut b = lo_bit;
    while b < hi_bit
        decreases hi_bit - b
    {
        bs.clear(b);
        b += 1u32;
    }
}

/// Checks whether every bit set in `src` outside `[def_lo, def_hi)` is set in `dst` (zero alloc).
fn bitset_diff_range_subset(src: &BitSet, def_lo: u32, def_hi: u32, dst: &BitSet) -> bool {
    for wi in 0usize..src.limbs.len() {
        let w = src.limbs[wi];
        if w == 0u64 {
            continue;
        }
        let base_bit = u32::truncate(wi.wrapping_mul(64usize));
        for bi in 0u32..64u32 {
            if ((w >> bi) & 1u64) != 0u64 {
                let bit = base_bit.wrapping_add(bi);
                let in_def = bit >= def_lo && bit < def_hi;
                if !in_def && !dst.test(bit) {
                    return false;
                }
            }
        }
    }
    true
}

/// Checks whether every operand slot bit in `opnds` is set in `bs` (zero allocation).
fn opnds_in_bitset(opnds: &[Opnd<CoreDX>], param_cnt: u32, bs: &BitSet) -> bool {
    for i in 0usize..opnds.len() {
        match opnd_slot_bit(&opnds[i], param_cnt) {
            Option::Some(bit) => {
                if !bs.test(bit) {
                    return false;
                }
            }
            Option::None => {}
        }
    }
    true
}

/// Checks whether every operand slot bit used by `inst` is set in `bs` (zero allocation).
fn inst_uses_in_bitset(inst: &Inst<CoreDX>, param_cnt: u32, bs: &BitSet) -> bool {
    match inst {
        Inst::Op(_, args) => opnds_in_bitset(args.as_slice(), param_cnt, bs),
        Inst::Call(_, args) => opnds_in_bitset(args.as_slice(), param_cnt, bs),
        Inst::CallInd(target, args) => {
            let t_ok = match opnd_slot_bit(target, param_cnt) {
                Option::Some(bit) => bs.test(bit),
                Option::None => true,
            };
            t_ok && opnds_in_bitset(args.as_slice(), param_cnt, bs)
        }
    }
}

/// Checks whether every operand slot bit used by `term` is set in `bs` (zero allocation).
fn term_uses_in_bitset(term: &Term<CoreDX>, param_cnt: u32, bs: &BitSet) -> bool {
    match term {
        Term::Jump(e) => opnds_in_bitset(e.args.as_slice(), param_cnt, bs),
        Term::Branch(cond, t_e, f_e) => {
            let c_ok = match opnd_slot_bit(cond, param_cnt) {
                Option::Some(bit) => bs.test(bit),
                Option::None => true,
            };
            c_ok
                && opnds_in_bitset(t_e.args.as_slice(), param_cnt, bs)
                && opnds_in_bitset(f_e.args.as_slice(), param_cnt, bs)
        }
        Term::Switch(scrut, cases, def_e) => {
            let s_ok = match opnd_slot_bit(scrut, param_cnt) {
                Option::Some(bit) => bs.test(bit),
                Option::None => true,
            };
            if !s_ok || !opnds_in_bitset(def_e.args.as_slice(), param_cnt, bs) {
                return false;
            }
            let cs = cases.as_slice();
            for ci in 0usize..cs.len() {
                if !opnds_in_bitset(cs[ci].1.args.as_slice(), param_cnt, bs) {
                    return false;
                }
            }
            true
        }
        Term::TailCall(_, args) => opnds_in_bitset(args.as_slice(), param_cnt, bs),
        Term::Return(vals) => opnds_in_bitset(vals.as_slice(), param_cnt, bs),
        Term::Trap(_) => true,
    }
}

/// Checks whether all upward-exposed `Opnd::Param(k)` operands in `opnds` are set in `bs`.
fn param_opnds_in_bitset(opnds: &[Opnd<CoreDX>], bs: &BitSet) -> bool {
    for i in 0usize..opnds.len() {
        match &opnds[i] {
            Opnd::Param(k) => {
                if !bs.test(*k) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// Checks whether all `Opnd::Param(k)` uses in `term` are set in `bs`.
fn term_param_uses_in_bitset(term: &Term<CoreDX>, bs: &BitSet) -> bool {
    match term {
        Term::Jump(e) => param_opnds_in_bitset(e.args.as_slice(), bs),
        Term::Branch(cond, t_e, f_e) => {
            let c_ok = match cond {
                Opnd::Param(k) => bs.test(*k),
                _ => true,
            };
            c_ok
                && param_opnds_in_bitset(t_e.args.as_slice(), bs)
                && param_opnds_in_bitset(f_e.args.as_slice(), bs)
        }
        Term::Switch(scrut, cases, def_e) => {
            let s_ok = match scrut {
                Opnd::Param(k) => bs.test(*k),
                _ => true,
            };
            if !s_ok || !param_opnds_in_bitset(def_e.args.as_slice(), bs) {
                return false;
            }
            let cs = cases.as_slice();
            for ci in 0usize..cs.len() {
                if !param_opnds_in_bitset(cs[ci].1.args.as_slice(), bs) {
                    return false;
                }
            }
            true
        }
        Term::TailCall(_, args) => param_opnds_in_bitset(args.as_slice(), bs),
        Term::Return(vals) => param_opnds_in_bitset(vals.as_slice(), bs),
        Term::Trap(_) => true,
    }
}

/// Computes backward dataflow `LiveSet`s (packed `live_in`, `live_out`, and per-instruction
/// `inst_live_out` `BitSet`s) across every block of Core function `core_fun`.
pub fn compute_backward_live_sets(
    core_fun: &FunArena<CoreDX>,
) -> (live: Radix<LiveSet>) with Alloc
    requires tree_entries_sorted(core_fun.blocks.view())
    ensures live.len() == core_fun.block_count()
{
    let blocks = core_fun.blocks.as_slice();
    let num_blks = blocks.len();
    if num_blks == 0usize {
        return Radix::new();
    }

    // Precompute block-level upward-exposed uses (`use_b`), defined result ranges, and successors.
    let mut block_uses: Vec<BitSet> = Vec::with_capacity(num_blks);
    let mut block_term_uses: Vec<BitSet> = Vec::with_capacity(num_blks);
    let mut block_def_ranges: Vec<(u32, u32)> = Vec::with_capacity(num_blks);
    let mut block_succs: Vec<Vec<usize>> = Vec::with_capacity(num_blks);

    for bi in 0usize..num_blks {
        let blk = &blocks[bi].1;
        let param_cnt = u32::truncate(blk.params.len());
        let mut total_res: u32 = 0u32;
        for ii in 0usize..blk.body.len() {
            total_res = total_res.saturating_add(u32::truncate(blk.body[ii].1.len()));
        }
        let def_lo = param_cnt;
        let def_hi = param_cnt.saturating_add(total_res);

        let mut term_u = BitSet::empty();
        add_term_uses_to_bitset(&mut term_u, &blk.term, param_cnt);

        // Compute exact upward-exposed uses by walking backwards from `term_u`.
        let mut cur = term_u.clone();
        let mut res_cursor = total_res;
        let mut ii = blk.body.len();
        while ii > 0usize
            decreases ii
        {
            ii -= 1usize;
            let inst_res = u32::truncate(blk.body[ii].1.len());
            res_cursor = res_cursor.saturating_sub(inst_res);
            let i_lo = param_cnt.saturating_add(res_cursor);
            let i_hi = i_lo.saturating_add(inst_res);
            clear_bit_range(&mut cur, i_lo, i_hi);
            add_inst_uses_to_bitset(&mut cur, &blk.body[ii].0, param_cnt);
        }

        let mut succs: Vec<usize> = Vec::new();
        match &blk.term {
            Term::Jump(e) => match find_block_dense_idx(blocks, e.to) {
                Option::Some(si) => succs.push(si),
                Option::None => {}
            },
            Term::Branch(_, t_e, f_e) => {
                match find_block_dense_idx(blocks, t_e.to) {
                    Option::Some(si) => succs.push(si),
                    Option::None => {}
                }
                match find_block_dense_idx(blocks, f_e.to) {
                    Option::Some(si) => succs.push(si),
                    Option::None => {}
                }
            }
            Term::Switch(_, cases, def_e) => {
                let cs = cases.as_slice();
                for ci in 0usize..cs.len() {
                    match find_block_dense_idx(blocks, cs[ci].1.to) {
                        Option::Some(si) => succs.push(si),
                        Option::None => {}
                    }
                }
                match find_block_dense_idx(blocks, def_e.to) {
                    Option::Some(si) => succs.push(si),
                    Option::None => {}
                }
            }
            Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => {}
        }

        block_uses.push(cur);
        block_term_uses.push(term_u);
        block_def_ranges.push((def_lo, def_hi));
        block_succs.push(succs);
    }

    let mut live_in: Vec<BitSet> = Vec::with_capacity(num_blks);
    let mut live_out: Vec<BitSet> = Vec::with_capacity(num_blks);
    for bi in 0usize..num_blks {
        live_in.push(block_uses[bi].clone());
        live_out.push(BitSet::empty());
    }

    // Bounded synchronous backward dataflow iteration (exact least fixpoint in <= num_blks + 1 passes).
    let max_passes = num_blks.saturating_add(1usize);
    for _pass in 0usize..max_passes {
        let mut changed = false;
        let mut bi = num_blks;
        while bi > 0usize
            decreases bi
        {
            bi -= 1usize;
            let mut new_out = live_out[bi].clone();
            let succs = &block_succs[bi];
            for si in 0usize..succs.len() {
                let sj = succs[si];
                new_out = new_out.union(&live_in[sj]);
            }
            let (def_lo, def_hi) = block_def_ranges[bi];
            let mut flowed = new_out.clone();
            clear_bit_range(&mut flowed, def_lo, def_hi);
            let new_in = block_uses[bi].union(&flowed);

            if !bitset_is_subset(&new_out, &live_out[bi]) || !bitset_is_subset(&new_in, &live_in[bi])
            {
                changed = true;
                live_out.update(bi, |slot| {
                    *slot = new_out;
                });
                live_in.update(bi, |slot| {
                    *slot = new_in;
                });
            }
        }
        if !changed {
            break;
        }
    }

    // Build per-block `LiveSet` including per-instruction `inst_live_out` in block order.
    let mut result: Vec<LiveSet> = Vec::with_capacity(num_blks);
    for bi in 0usize..num_blks
        invariant result.len() == bi
    {
        let blk = &blocks[bi].1;
        let param_cnt = u32::truncate(blk.params.len());
        let body_len = blk.body.len();
        let mut total_res: u32 = 0u32;
        for ii in 0usize..body_len {
            total_res = total_res.saturating_add(u32::truncate(blk.body[ii].1.len()));
        }

        let mut rev_inst_live: Vec<BitSet> = Vec::with_capacity(body_len);
        let mut cur = live_out[bi].union(&block_term_uses[bi]);
        let mut res_cursor = total_res;
        let mut ii = body_len;
        while ii > 0usize
            decreases ii
        {
            ii -= 1usize;
            rev_inst_live.push(cur.clone());
            let inst_res = u32::truncate(blk.body[ii].1.len());
            res_cursor = res_cursor.saturating_sub(inst_res);
            let i_lo = param_cnt.saturating_add(res_cursor);
            let i_hi = i_lo.saturating_add(inst_res);
            clear_bit_range(&mut cur, i_lo, i_hi);
            add_inst_uses_to_bitset(&mut cur, &blk.body[ii].0, param_cnt);
        }

        let mut inst_live_out: Vec<BitSet> = Vec::with_capacity(body_len);
        let mut ri = rev_inst_live.len();
        while ri > 0usize
            decreases ri
        {
            ri -= 1usize;
            inst_live_out.push(rev_inst_live[ri].clone());
        }

        let final_in = live_in[bi].union(&cur);
        result.push(LiveSet {
            live_in: final_in,
            live_out: live_out[bi].clone(),
            inst_live_out,
        });
    }

    Radix::from_vec(result)
}

/// Verifies in one linear pass over `core_fun` that `live` is a valid backward post-fixpoint
/// (`live_in(b) >= use(b) U (live_out(b) \ def(b))` and `live_out(b) >= U_{s in succ(b)} live_in(s)`),
/// matching the kernel checker's post-fixpoint liveness rule ((2)).
pub fn verify_live_post_fixpoint(
    core_fun: &FunArena<CoreDX>,
    live: &Radix<LiveSet>,
) -> (valid: bool)
    requires tree_entries_sorted(core_fun.blocks.view())
    ensures valid ==> live.len() == core_fun.block_count()
{
    let blocks = core_fun.blocks.as_slice();
    if live.len() != blocks.len() {
        return false;
    }

    for bi in 0usize..blocks.len() {
        let blk = &blocks[bi].1;
        let ls = &live.slots[bi];
        let param_cnt = u32::truncate(blk.params.len());
        let body_len = blk.body.len();
        let has_inst_live = ls.inst_live_out.len() == body_len;
        if ls.inst_live_out.len() != 0usize && !has_inst_live {
            return false;
        }

        // 1. Check `live_out(b) >= live_in(s)` for every control-flow successor `s`.
        match &blk.term {
            Term::Jump(e) => match find_block_dense_idx(blocks, e.to) {
                Option::Some(si) => {
                    if !bitset_is_subset(&live.slots[si].live_in, &ls.live_out) {
                        return false;
                    }
                }
                Option::None => {}
            },
            Term::Branch(_, t_e, f_e) => {
                match find_block_dense_idx(blocks, t_e.to) {
                    Option::Some(si) => {
                        if !bitset_is_subset(&live.slots[si].live_in, &ls.live_out) {
                            return false;
                        }
                    }
                    Option::None => {}
                }
                match find_block_dense_idx(blocks, f_e.to) {
                    Option::Some(si) => {
                        if !bitset_is_subset(&live.slots[si].live_in, &ls.live_out) {
                            return false;
                        }
                    }
                    Option::None => {}
                }
            }
            Term::Switch(_, cases, def_e) => {
                let cs = cases.as_slice();
                for ci in 0usize..cs.len() {
                    match find_block_dense_idx(blocks, cs[ci].1.to) {
                        Option::Some(si) => {
                            if !bitset_is_subset(&live.slots[si].live_in, &ls.live_out) {
                                return false;
                            }
                        }
                        Option::None => {}
                    }
                }
                match find_block_dense_idx(blocks, def_e.to) {
                    Option::Some(si) => {
                        if !bitset_is_subset(&live.slots[si].live_in, &ls.live_out) {
                            return false;
                        }
                    }
                    Option::None => {}
                }
            }
            Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => {}
        }

        // 2. Check block-level `live_in(b) >= use_param(b) U (live_out(b) \ def(b))`.
        let mut total_res: u32 = 0u32;
        for ii in 0usize..body_len {
            total_res = total_res.saturating_add(u32::truncate(blk.body[ii].1.len()));
        }
        let def_lo = param_cnt;
        let def_hi = param_cnt.saturating_add(total_res);
        if !bitset_diff_range_subset(&ls.live_out, def_lo, def_hi, &ls.live_in) {
            return false;
        }
        if !term_param_uses_in_bitset(&blk.term, &ls.live_in) {
            return false;
        }
        for ii in 0usize..body_len {
            let ok = match &blk.body[ii].0 {
                Inst::Op(_, args) => param_opnds_in_bitset(args.as_slice(), &ls.live_in),
                Inst::Call(_, args) => param_opnds_in_bitset(args.as_slice(), &ls.live_in),
                Inst::CallInd(target, args) => {
                    let t_ok = match target {
                        Opnd::Param(k) => ls.live_in.test(*k),
                        _ => true,
                    };
                    t_ok && param_opnds_in_bitset(args.as_slice(), &ls.live_in)
                }
            };
            if !ok {
                return false;
            }
        }

        // 3. Check per-instruction backward post-fixpoint when `inst_live_out` is populated.
        if has_inst_live && body_len > 0usize {
            let last_live = &ls.inst_live_out[body_len - 1usize];
            if !bitset_is_subset(&ls.live_out, last_live) {
                return false;
            }
            if !term_uses_in_bitset(&blk.term, param_cnt, last_live) {
                return false;
            }
            let mut res_off: u32 = 0u32;
            for ii in 0usize..body_len {
                let inst_res = u32::truncate(blk.body[ii].1.len());
                let i_lo = param_cnt.saturating_add(res_off);
                let i_hi = i_lo.saturating_add(inst_res);
                let before_bs = if ii == 0usize {
                    &ls.live_in
                } else {
                    &ls.inst_live_out[ii - 1usize]
                };
                let after_bs = &ls.inst_live_out[ii];
                if !inst_uses_in_bitset(&blk.body[ii].0, param_cnt, before_bs) {
                    return false;
                }
                if !bitset_diff_range_subset(after_bs, i_lo, i_hi, before_bs) {
                    return false;
                }
                res_off = res_off.saturating_add(inst_res);
            }
        }
    }

    true
}

/// Encodes a fresh source node with storage `(placement, reg_ty)` into `builder.loc_encoder`.
pub fn alloc_witness_loc(
    builder: &mut CoreMirWitnessBuilder,
    placement: Placement,
    reg_ty: MirRegTyX,
) -> (loc: Loc) with Alloc
    requires builder.loc_encoder.placements.len() == builder.loc_encoder.reg_tys.len()
        && builder.loc_encoder.placements.len() < (u32::MAX as usize)
    ensures loc.placement == placement
{
    builder.loc_encoder.bind_node(placement, reg_ty)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// A freshly constructed `CoreMirWitnessBuilder` starts with sorted empty `heads`/`calls` and zero facts.
#[simp]
pub law fresh_core_mir_witness_builder_empty()
    ensures CoreMirWitnessBuilder::new().witness.walk_len() == 0usize
        && CoreMirWitnessBuilder::new().witness.fact_count() == 0usize
        && core_mir_witness_wf_spec(&CoreMirWitnessBuilder::new().witness, 0)
    by crush([CoreMirWitnessBuilder::new::ensures(), core_mir_witness_wf_spec]);
