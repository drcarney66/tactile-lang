//! `Loc` placement and packed token-region encoders for Core->MIR witnesses (`machine/mir/locs.tl`).
//!
//! Produces `ir::witness::{Loc, Placement, RegionFacts, LiveSet}` entries consumed by
//! `Sim<CoreMir>`:
//! - Maps each Core value to its MIR `Placement` (virtual register, frame slot `(offset, size)`,
//!   fat `(ptr, len)` slice into a frozen token region, packed region bit, or erased ghost token);
//! - Tracks linear token regions and split sub-regions (`&mut [T]`) in `RegionTable`,
//!   enforcing `Freeze` / `SliceOf` / `Thaw` discipline and computing exact store kill masks;
//! - Encodes per-block packed `RegionFacts` (`entry_mask`, sequential `store_kills`) and
//!   verifies post-fixpoint backward `LiveSet` liveness before emitting `SimWitness` data.

use crate::mir::dialect::MirRegTyX;
use crate::mir::sym::{CoreMir, check_store_live_safe, kill_mask_covers_addr, mir_mem_agrees_regions};
use derive::copy::derive;
use door::api::MAX_QUOTE_NAT_LIT_BITS;
use ir::dialect::{BitSet, Radix};
use ir::witness::{LiveSet, Loc, Placement, RegionFacts};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::pack::{bits_disjoint, bits_test};
use pcb::sim::rule::SymOp;
use pcb::sim::symcorr::SymCorr;
use pcb::sim::witness::{Loc as GhostLoc, Placement as GhostPlacement};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use tactics_api::attrs::simp;

// ============================================================================
// 1. Token & Frame-Slot Region Descriptors
// ============================================================================

/// Dense packed region bit identifier indexing `RegionFacts.entry_mask`, `store_kills`, and
/// `MirSt.regions` / `MirSt.frozen`.
#[derive(Copy, Clone, Eq, Ord, Hash, Default)]
pub struct RegionId(pub u32);

impl RegionId {
    /// Constructs a `RegionId` from dense bit index `bit`.
    pub open(pub) fn new(bit: u32) -> (r: RegionId)
        ensures r.0 == bit
    {
        RegionId(bit)
    }

    /// Extracts the underlying packed bit index.
    pub open(pub) fn bit(self) -> (b: u32)
        ensures b == self.0
    {
        self.0
    }

    /// Whether this region bit fits inside a single bounded `Nat` literal (`< 4096`).
    pub open(pub) fn fits_single_nat_lit(self) -> (ok: bool)
        ensures ok <==> ((self.0 as usize) < MAX_QUOTE_NAT_LIT_BITS)
    {
        (self.0 as usize) < MAX_QUOTE_NAT_LIT_BITS
    }
}

/// Classification of a tracked MIR memory region.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum RegionKind {
    /// Function-local stack frame slot `(byte_offset, byte_len)` for aggregates or spilled values.
    FrameSlot,
    /// Typed heap/memory cell region backing a linear `PointsTo<T>` or `PointsToArray<T>` token.
    TokenCells,
    /// Raw byte region backing a linear `PointsToBytes` token.
    TokenBytes,
    /// Read-only shared slice region produced by `Freeze` + `SliceOf`.
    FrozenSlice,
    /// Disjoint sub-region split off a parent token region (e.g. `&mut v[a..b]`).
    SubRegion,
}

/// Executable descriptor of one MIR memory region tracked during Core->MIR lowering.
#[derive(Copy, Clone, Eq, Hash)]
pub struct RegionDesc {
    /// Packed region bit index in `RegionFacts` and `MachIface.footprint`.
    pub id: RegionId,
    /// Storage classification (`FrameSlot`, `TokenCells`, `TokenBytes`, `FrozenSlice`, `SubRegion`).
    pub kind: RegionKind,
    /// Layout table entry index (`LayoutId.0`) of the element or aggregate stored in this region.
    pub layout_id: u32,
    /// Base virtual-register slot holding the region's address (`0` for direct frame slots).
    pub base_vreg: u32,
    /// Byte offset from the base slot or frame pointer.
    pub byte_offset: u64,
    /// Byte length of the region (or element count * `elem_bytes`).
    pub byte_len: u64,
    /// Stride in bytes of each addressed element (`1` for bytes, `layout.size` for typed cells).
    pub elem_bytes: u64,
    /// Optional parent region from which this sub-region was split (`Option::None` for root regions).
    pub parent: Option<RegionId>,
}

impl RegionDesc {
    /// Whether this region is disjoint by linearity from `other` (distinct root token regions or
    /// non-overlapping frame slots / sub-ranges).
    pub open(pub) fn is_statically_disjoint(&self, other: &RegionDesc) -> (disjoint: bool)
        ensures disjoint ==> (self.id != other.id
            || self.kind == RegionKind::FrameSlot
            || other.kind == RegionKind::FrameSlot)
    {
        match (self.kind, other.kind) {
            (RegionKind::FrameSlot, RegionKind::FrameSlot) => {
                self.byte_offset.saturating_add(self.byte_len) <= other.byte_offset
                    || other.byte_offset.saturating_add(other.byte_len) <= self.byte_offset
            }
            (RegionKind::FrameSlot, _) | (_, RegionKind::FrameSlot) => true,
            _ => {
                self.id != other.id
                    && self.parent != Option::Some(other.id)
                    && other.parent != Option::Some(self.id)
            }
        }
    }
}

/// Errors reported by the untrusted Core->MIR region/location encoder before kernel admission.
#[derive(Copy, Clone, Eq, Hash)]
pub enum LocEncodeErr {
    /// Attempted to write to a region currently marked frozen (`Freeze` without matching `Thaw`).
    WriteToFrozenRegion { region: RegionId },
    /// Attempted to thaw a region while at least one derived slice bit is still live ((4)`).
    ThawWithLiveSlice { region: RegionId },
    /// Store kill mask overlapped a region fact that is still live in post-fixpoint `LiveSet` ((2)`).
    StoreKillsLiveFact { region: RegionId },
    /// Load referenced a region bit not present in the block's active `RegionFacts` mask ((1)`).
    LoadMissingRegionFact { region: RegionId },
    /// Region bit table exceeded the single-literal bound `MAX_QUOTE_NAT_LIT_BITS`.
    RegionCapacityExceeded,
}

// ============================================================================
// 2. `RegionTable`, `LocEncoder`, `BlockRegionEncoder`, and `LiveSetBuilder`
// ============================================================================

/// Per-function table of tracked frame-slot and linear-token regions.
///
/// Maintains the frozen-region bitset and per-region derived-slice bitsets so `Freeze` ->
/// `SliceOf` -> `Thaw` and sub-region `Split` / `Join` encode cleanly into `RegionFacts`.
pub struct RegionTable {
    /// Dense table of allocated `RegionDesc` records indexed by `RegionId.0`.
    pub regions: Vec<RegionDesc>,
    /// Packed bitset of regions currently frozen for shared slice reads (`MirSt.frozen`).
    pub frozen_mask: BitSet,
    /// Per-region bitset of derived `SliceOf` slice-slot IDs that must be dead before `Thaw`.
    pub derived_slices: Vec<BitSet>,
}

impl Drop for RegionTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RegionTable { regions, frozen_mask, derived_slices } = self;
        let _ = (regions, frozen_mask, derived_slices);
    }
}

impl Default for RegionTable {
    fn default() -> (t: RegionTable)
        ensures t.len() == 0usize
    {
        RegionTable::new()
    }
}

impl RegionTable {
    /// Creates an empty `RegionTable` with zero regions and empty `frozen_mask`.
    pub fn new() -> (t: RegionTable)
        ensures t.len() == 0usize && t.frozen_mask.view() == 0
    {
        RegionTable {
            regions: Vec::new(),
            frozen_mask: BitSet::empty(),
            derived_slices: Vec::new(),
        }
    }

    /// Number of tracked regions in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.regions.view().len()
    {
        self.regions.len()
    }

    /// Allocates a new region descriptor and returns its dense `RegionId`.
    pub fn alloc_region(
        &mut self,
        kind: RegionKind,
        layout_id: u32,
        base_vreg: u32,
        byte_offset: u64,
        byte_len: u64,
        elem_bytes: u64,
        parent: Option<RegionId>,
    ) -> (res: Result<RegionId, LocEncodeErr>) with Alloc
        ensures match res {
            Result::Ok(rid) => rid.fits_single_nat_lit(),
            Result::Err(_) => true,
        }
    {
        let next_idx = self.regions.len();
        if next_idx >= MAX_QUOTE_NAT_LIT_BITS {
            return Result::Err(LocEncodeErr::RegionCapacityExceeded);
        }
        let rid = RegionId::new(u32::truncate(next_idx));
        self.regions.push(RegionDesc {
            id: rid,
            kind,
            layout_id,
            base_vreg,
            byte_offset,
            byte_len,
            elem_bytes,
            parent,
        });
        self.derived_slices.push(BitSet::empty());
        Result::Ok(rid)
    }

    /// Splits a disjoint sub-region (e.g. `&mut v[a..b]` or `TokPrim::Take(i)`) off `parent`.
    pub fn split_subregion(
        &mut self,
        parent: RegionId,
        byte_offset: u64,
        byte_len: u64,
    ) -> (res: Result<RegionId, LocEncodeErr>) with Alloc
        ensures match res {
            Result::Ok(rid) => rid.fits_single_nat_lit(),
            Result::Err(_) => true,
        }
    {
        if self.frozen_mask.test(parent.bit()) {
            return Result::Err(LocEncodeErr::WriteToFrozenRegion { region: parent });
        }
        let p_desc = match self.regions.get(parent.bit() as usize) {
            Option::Some(d) => *d,
            Option::None => return Result::Err(LocEncodeErr::LoadMissingRegionFact { region: parent }),
        };
        let abs_offset = p_desc.byte_offset.saturating_add(byte_offset);
        self.alloc_region(
            RegionKind::SubRegion,
            p_desc.layout_id,
            p_desc.base_vreg,
            abs_offset,
            byte_len,
            p_desc.elem_bytes,
            Option::Some(parent),
        )
    }

    /// Marks region `r` as frozen (`Freeze`) so subsequent `SliceOf` reads need no copy ((4)`).
    pub fn freeze(&mut self, r: RegionId) with Alloc
        ensures self.frozen_mask.test(r.bit())
    {
        self.frozen_mask.set(r.bit());
    }

    /// Records a derived slice slot `slice_slot` depending on frozen region `r`.
    pub fn record_derived_slice(&mut self, r: RegionId, slice_slot: u32) with Alloc
        ensures true
    {
        let idx = r.bit() as usize;
        if idx < self.derived_slices.len() {
            self.derived_slices.update(idx, |bs| bs.set(slice_slot));
        }
    }

    /// Thaws frozen region `r` (`Thaw`) once `live_after` is disjoint from all derived slices of `r`.
    pub fn thaw(&mut self, r: RegionId, live_after: &BitSet) -> (res: Result<(), LocEncodeErr>)
        ensures match res {
            Result::Ok(()) => !self.frozen_mask.test(r.bit()),
            Result::Err(_) => true,
        }
    {
        let idx = r.bit() as usize;
        if idx < self.derived_slices.len() {
            if !LiveSetBuilder::is_store_live_safe(live_after, &self.derived_slices[idx]) {
                return Result::Err(LocEncodeErr::ThawWithLiveSlice { region: r });
            }
        }
        self.frozen_mask.clear(r.bit());
        Result::Ok(())
    }

    /// Computes the exact packed kill-mask `BitSet` for a store into region `target`, refusing
    /// writes to frozen regions and excluding statically disjoint linear token regions.
    pub fn kill_mask_for_store(&self, target: RegionId) -> (res: Result<BitSet, LocEncodeErr>)
        with Alloc
        ensures match res {
            Result::Ok(km) => km.test(target.bit()),
            Result::Err(_) => true,
        }
    {
        if self.frozen_mask.test(target.bit()) {
            return Result::Err(LocEncodeErr::WriteToFrozenRegion { region: target });
        }
        let mut kill = BitSet::empty();
        kill.set(target.bit());
        if let Option::Some(t_desc) = self.regions.get(target.bit() as usize) {
            for i in 0usize..self.regions.len() {
                let other = &self.regions[i];
                if !t_desc.is_statically_disjoint(other) {
                    if self.frozen_mask.test(other.id.bit()) {
                        return Result::Err(LocEncodeErr::WriteToFrozenRegion { region: other.id });
                    }
                    kill.set(other.id.bit());
                }
            }
        }
        Result::Ok(kill)
    }
}

/// Encodes Core value-numbered nodes into MIR `ir::witness::Loc` placements.
pub struct LocEncoder {
    /// Per-source-node assigned MIR `Placement`.
    pub placements: Radix<Placement>,
    /// Per-source-node MIR register class recorded into `MirFunSpecX.reg_tys`.
    pub reg_tys: Radix<MirRegTyX>,
}

impl Drop for LocEncoder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LocEncoder { placements, reg_tys } = self;
        let _ = (placements, reg_tys);
    }
}

impl Default for LocEncoder {
    fn default() -> (e: LocEncoder)
        ensures e.placements.len() == 0usize && e.reg_tys.len() == 0usize
    {
        LocEncoder::new()
    }
}

impl LocEncoder {
    /// Creates an empty `LocEncoder`.
    pub fn new() -> (e: LocEncoder)
        ensures e.placements.len() == 0usize && e.reg_tys.len() == 0usize
    {
        LocEncoder {
            placements: Radix::new(),
            reg_tys: Radix::new(),
        }
    }

    /// Encodes a register-resident scalar or pointer value `src_node` in virtual register `vreg`.
    pub open(pub) fn loc_reg(src_node: u32, vreg: u32) -> (loc: Loc)
        ensures loc == (Loc { src_node, placement: Placement::Reg(vreg) })
    {
        Loc::new(src_node, Placement::Reg(vreg))
    }

    /// Encodes a frame-slot value `src_node` at `(byte_offset, byte_size)`.
    pub open(pub) fn loc_frame(src_node: u32, byte_offset: u32, byte_size: u32) -> (loc: Loc)
        ensures loc == (Loc { src_node, placement: Placement::Frame(byte_offset, byte_size) })
    {
        Loc::new(src_node, Placement::Frame(byte_offset, byte_size))
    }

    /// Encodes a fat `(ptr, len)` slice value `src_node` backed by a frozen token region.
    pub open(pub) fn loc_slice(src_node: u32, ptr_vreg: u32, len_vreg: u32) -> (loc: Loc)
        ensures loc == (Loc { src_node, placement: Placement::Slice(ptr_vreg, len_vreg) })
    {
        Loc::new(src_node, Placement::Slice(ptr_vreg, len_vreg))
    }

    /// Encodes a memory-region-backed value `src_node` tied to packed `RegionId` `r`.
    pub open(pub) fn loc_region(src_node: u32, r: RegionId) -> (loc: Loc)
        ensures loc == (Loc { src_node, placement: Placement::Region(r.bit()) })
    {
        Loc::new(src_node, Placement::Region(r.bit()))
    }

    /// Encodes an erased linear ghost token `src_node` (`Placement::Erased`).
    pub open(pub) fn loc_erased(src_node: u32) -> (loc: Loc)
        ensures loc == (Loc { src_node, placement: Placement::Erased })
    {
        Loc::new(src_node, Placement::Erased)
    }

    /// Records the `(placement, reg_ty)` assigned to the next dense source node and returns its `Loc`.
    pub fn bind_node(&mut self, placement: Placement, reg_ty: MirRegTyX) -> (loc: Loc) with Alloc
        requires self.placements.len() == self.reg_tys.len()
            && self.placements.len() < (u32::MAX as usize)
        ensures self.placements.len() == old(self).placements.len() + 1usize
        ensures self.reg_tys.len() == old(self).reg_tys.len() + 1usize
        ensures loc.placement == placement
    {
        let idx = self.placements.push(placement);
        let _ = self.reg_tys.push(reg_ty);
        Loc::new(u32::truncate(idx), placement)
    }
}

/// Per-block encoder producing packed `ir::witness::RegionFacts` (`entry_mask` + sequential
/// `store_kills`) checked in O(1) per load/store by `Sim<CoreMir>`.
pub struct BlockRegionEncoder {
    /// Packed region facts valid on block entry.
    pub entry_mask: BitSet,
    /// Current active region facts after all prior stores in this block.
    pub active_mask: BitSet,
    /// Sequential per-store kill masks recorded in block walk order.
    pub store_kills: Vec<BitSet>,
}

impl Drop for BlockRegionEncoder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BlockRegionEncoder { entry_mask, active_mask, store_kills } = self;
        let _ = (entry_mask, active_mask, store_kills);
    }
}

impl BlockRegionEncoder {
    /// Starts encoding one block whose entry facts are `entry_mask`.
    pub fn start(entry_mask: BitSet) -> (enc: BlockRegionEncoder) with Alloc
        ensures enc.store_kills.len() == 0usize
    {
        let active = entry_mask.clone();
        BlockRegionEncoder {
            entry_mask,
            active_mask: active,
            store_kills: Vec::new(),
        }
    }

    /// Verifies that a load from `region` is justified by an active bit in `self.active_mask` ((1)`).
    pub fn check_load(&self, region: RegionId) -> (res: Result<(), LocEncodeErr>)
        ensures res.is_ok() <==> self.active_mask.test(region.bit())
    {
        if self.active_mask.test(region.bit()) {
            Result::Ok(())
        } else {
            Result::Err(LocEncodeErr::LoadMissingRegionFact { region })
        }
    }

    /// Records a store with `kill_mask` verified disjoint from post-fixpoint `live_after`, clears
    /// `kill_mask` from `self.active_mask`, and re-establishes `written_region` if provided ((2)`).
    pub fn record_store(
        &mut self,
        written_region: Option<RegionId>,
        kill_mask: BitSet,
        live_after: &BitSet,
    ) -> (res: Result<(), LocEncodeErr>) with Alloc
        ensures match res {
            Result::Ok(()) => self.store_kills.len() == old(self).store_kills.len() + 1usize,
            Result::Err(_) => true,
        }
    {
        if !LiveSetBuilder::is_store_live_safe(live_after, &kill_mask) {
            let err_region = match written_region {
                Option::Some(r) => r,
                Option::None => RegionId::new(0u32),
            };
            return Result::Err(LocEncodeErr::StoreKillsLiveFact { region: err_region });
        }
        let shared = if self.active_mask.limbs.len() < kill_mask.limbs.len() {
            self.active_mask.limbs.len()
        } else {
            kill_mask.limbs.len()
        };
        for i in 0usize..shared {
            let k = kill_mask.limbs[i];
            self.active_mask.limbs.update(i, |w| *w = *w & (!k));
        }
        if let Option::Some(wr) = written_region {
            self.active_mask.set(wr.bit());
        }
        self.store_kills.push(kill_mask);
        Result::Ok(())
    }

    /// Finalizes this block into its packed `ir::witness::RegionFacts` witness entry.
    pub fn finish(self) -> (rf: RegionFacts) with Alloc
        ensures rf.store_kills.len() == self.store_kills.len()
    {
        let BlockRegionEncoder { entry_mask, active_mask, store_kills } = self;
        let _ = active_mask;
        RegionFacts { entry_mask, store_kills }
    }
}

/// Computes and locally validates per-block backward post-fixpoint `LiveSet` witnesses ((2)).
pub struct LiveSetBuilder {
    /// Per-block packed liveness sets indexed by dense block ID.
    pub blocks: Radix<LiveSet>,
}

impl Drop for LiveSetBuilder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LiveSetBuilder { blocks } = self;
        let _ = blocks;
    }
}

impl LiveSetBuilder {
    /// Creates an empty `LiveSetBuilder`.
    pub fn new() -> (b: LiveSetBuilder)
        ensures b.blocks.len() == 0usize
    {
        LiveSetBuilder { blocks: Radix::new() }
    }

    /// Verifies locally that `live_after` and `kill` are bitwise disjoint (mirroring
    /// `Machine.checkStoreLiveSafe`,(2)).
    pub fn is_store_live_safe(live_after: &BitSet, kill: &BitSet) -> (safe: bool)
        ensures safe <==> bits_disjoint(live_after.view(), kill.view())
    {
        let shared = if live_after.limbs.len() < kill.limbs.len() {
            live_after.limbs.len()
        } else {
            kill.limbs.len()
        };
        for i in 0usize..shared {
            if (live_after.limbs[i] & kill.limbs[i]) != 0u64 {
                return false;
            }
        }
        true
    }

    /// Finalizes all computed `LiveSet` entries as `Radix<LiveSet>` for `SimWitness.live`.
    pub fn finish(self) -> (live: Radix<LiveSet>)
        ensures live.len() == self.blocks.len()
    {
        let LiveSetBuilder { blocks } = self;
        blocks
    }
}

// ============================================================================
// 3. Ghost Encoding Specifications & Laws
// ============================================================================

/// Ghost predicate connecting `Loc::Region(r)` to `CoreMir::check_load_region`.
pub open(pub) ghost fn loc_region_load_ok<Wo: Oracle, X: Exts>(
    op: SymOp,
    src_node: Nat,
    r: Nat,
    mask: Nat,
) -> bool {
    CoreMir::<Wo, X>::check_load_region(
        op,
        GhostLoc { src_node, placement: GhostPlacement::Region(r) },
        mask,
    )
}

/// A `Placement::Region(r)` load passes `CoreMir::check_load_region` iff `bits_test(mask, r) == true`.
#[simp]
pub law loc_region_load_iff_bits_test<Wo: Oracle, X: Exts>(
    op: SymOp,
    src_node: Nat,
    r: Nat,
    mask: Nat,
)
    ensures loc_region_load_ok::<Wo, X>(op, src_node, r, mask) == bits_test(mask, r)
    by crush([loc_region_load_ok, CoreMir::check_load_region]);

/// `LocEncoder::loc_erased(n)` always assigns `Placement::Erased`.
#[simp]
pub law loc_erased_is_erased(src_node: u32)
    ensures LocEncoder::loc_erased(src_node).placement == Placement::Erased
    by crush([LocEncoder::loc_erased]);

/// Re-exports of Core->MIR memory-bridge ghost predicates for region-encoder callers.
pub open(pub) ghost fn block_entry_mem_ok(
    st: crate::mir::dialect::MirSt,
    mask: Nat,
    addr: Nat,
    kill: Nat,
    live_after: Nat,
) -> Prop {
    mir_mem_agrees_regions(st, mask)
        && kill_mask_covers_addr(st, addr, kill)
        && check_store_live_safe(live_after, kill) == true
}
