//! Callee memory `Footprint` descriptors and MIR footprint-frame preservation (`machine/mir/footprint.tl`).
//!
//! Ghost definitions bind 1-to-1 to `machine/lean/CoreMir.lean` (`Machine.MirFootprintFrame`,
//! `Machine.MirFootprintFrame.refl`, `Machine.MirFootprintFrame.trans`), connecting MIR's packed
//! `MachIface.footprint` bitset to/`tcb::spec::abi::import::Footprint` ((5)).
//!
//! Executable `CalleeFootprint` descriptors summarize every region a function may read or write
//! (including indirect-return `x8`/`rdi` buffers and foreign `ImportContract` footprints) so
//! Core->MIR lowering populates `MachIface.footprint` and determines which caller `RegionFacts`
//! survive a call (`mask \ callee.footprint`).

use crate::mir::dialect::{MirDX, MirOpX, MirRegion, MirSt};
use crate::mir::locs::RegionId;
use derive::copy::derive;
use ir::dialect::{BitSet, FunId, Tree, tree_entries_sorted};
use ir::fun::{Callee, Inst, Term};
use ir::prog::{MachIfaces, ProgArena};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use pcb::pack::{bits_diff, bits_test};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use tactics_api::attrs::simp;
pub use tcb::spec::abi::import::{Footprint as AbiFootprint, MemRange, in_footprint};

// ============================================================================
// 1. Ghost Footprint-Frame Relation (`CoreMir.lean`)
// ============================================================================

/// Footprint-frame preservation between entry state `st0` and return state `st1`: every memory
/// region bit `r_bit` outside `footprint` (`bits_test(footprint, r_bit) == false`) keeps every
/// backing cell in `st0.mem` unchanged (`Machine.MirFootprintFrame`).
#[kernel("Machine.MirFootprintFrame")]
pub ghost fn mir_footprint_frame(footprint: Nat, st0: MirSt, st1: MirSt) -> Prop;

/// Reflexivity of `mir_footprint_frame`: any unchanged state preserves every region outside `fp`
/// (`Machine.MirFootprintFrame.refl`).
#[kernel("Machine.MirFootprintFrame.refl")]
pub law mir_footprint_frame_refl(fp: Nat, st: MirSt)
    ensures mir_footprint_frame(fp, st, st);

/// Transitivity of `mir_footprint_frame` across sequential steps or nested calls when region
/// descriptors outside `fp` remain registered (`Machine.MirFootprintFrame.trans`).
#[kernel("Machine.MirFootprintFrame.trans")]
pub law mir_footprint_frame_trans(fp: Nat, s0: MirSt, s1: MirSt, s2: MirSt)
    requires mir_footprint_frame(fp, s0, s1)
        && mir_footprint_frame(fp, s1, s2)
        && (forall r_bit: Nat {
            bits_test(fp, r_bit) == false ==> s1.regions.get(r_bit) == s0.regions.get(r_bit)
        })
    ensures mir_footprint_frame(fp, s0, s2);

/// Ghost helper: address `addr` belongs to a registered region `reg` at `r_bit` outside `fp_mask`.
pub open(pub) ghost fn addr_outside_footprint(
    fp_mask: Nat,
    st: MirSt,
    r_bit: Nat,
    reg: MirRegion,
    addr: Nat,
) -> Prop {
    bits_test(fp_mask, r_bit) == false
        && st.regions.get(r_bit) == Option::Some(reg)
        && reg.contains(addr) == true
}

// ============================================================================
// 2. Executable Callee `Footprint` Descriptors
// ============================================================================

/// Access mode of one memory region entry inside a callee's footprint descriptor.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum RegionAccess {
    /// Callee only reads bytes in this region (for example a frozen shared slice `&[T]`).
    ReadOnly,
    /// Callee may overwrite bytes in this region (must set its bit in `MachIface.footprint`).
    ReadWrite,
}

/// Structured description of one region touched by a callee (used for `tl-replay --print`
/// diagnostics and/`ExportSpec.footprint` assembly).
#[derive(Copy, Clone, Eq, Hash)]
pub struct FootprintEntry {
    /// Packed region bit index in `MachIface.footprint`.
    pub region: RegionId,
    /// Optional parameter ordinal supplying the region's base pointer/token (`Option::None` for
    /// indirect-return buffers or global data).
    pub param_ix: Option<u32>,
    /// Whether this region is read-only or writable by the callee.
    pub access: RegionAccess,
    /// Static byte extent when known (for fixed-size `&mut T` / indirect `sret` buffers).
    pub byte_len: Option<u64>,
}

/// Complete callee memory-footprint descriptor combining packed bitsets with structured entries.
#[derive(Clone, Eq)]
pub struct CalleeFootprint {
    /// Packed bitset of writable regions (`MachIface.footprint`).
    pub write_mask: BitSet,
    /// Packed bitset of read-only regions (does not kill caller `RegionFacts`).
    pub read_mask: BitSet,
    /// Structured per-region access entries for diagnostics and exported ABI lifting.
    pub entries: Vec<FootprintEntry>,
    /// Whether the callee writes a caller-supplied indirect return buffer (`x8` / `rdi`).
    pub writes_indirect_ret: bool,
    /// Whether the callee performs at least one imported foreign or world call.
    pub calls_extern: bool,
}

impl Drop for CalleeFootprint {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CalleeFootprint {
            write_mask,
            read_mask,
            entries,
            writes_indirect_ret: _,
            calls_extern: _,
        } = self;
        let _ = (write_mask, read_mask, entries);
    }
}

impl Default for CalleeFootprint {
    fn default() -> (fp: CalleeFootprint)
        ensures fp.is_pure()
    {
        CalleeFootprint::pure()
    }
}

impl CalleeFootprint {
    /// Constructs an empty read-only / pure footprint with zero written regions.
    pub fn pure() -> (fp: CalleeFootprint)
        ensures fp.write_mask.view() == 0
            && fp.read_mask.view() == 0
            && fp.entries.len() == 0usize
            && !fp.writes_indirect_ret
            && !fp.calls_extern
    {
        CalleeFootprint {
            write_mask: BitSet::empty(),
            read_mask: BitSet::empty(),
            entries: Vec::new(),
            writes_indirect_ret: false,
            calls_extern: false,
        }
    }

    /// Whether `self` writes zero regions, writes no indirect return buffer, and calls no externs.
    pub open(pub) fn is_pure(&self) -> (pure: bool)
        ensures pure <==> (self.write_mask.view() == 0 && !self.writes_indirect_ret && !self.calls_extern)
    {
        self.write_mask.is_empty() && !self.writes_indirect_ret && !self.calls_extern
    }

    /// Records a writable region `region` in `self.write_mask` and `self.entries`.
    pub fn add_write(
        &mut self,
        region: RegionId,
        param_ix: Option<u32>,
        byte_len: Option<u64>,
    ) with Alloc
        ensures self.write_mask.test(region.bit())
        ensures self.entries.len() == old(self).entries.len() + 1usize
    {
        self.write_mask.set(region.bit());
        self.entries.push(FootprintEntry {
            region,
            param_ix,
            access: RegionAccess::ReadWrite,
            byte_len,
        });
    }

    /// Records a read-only region `region` in `self.read_mask` and `self.entries` without altering
    /// `self.write_mask`.
    pub fn add_read(
        &mut self,
        region: RegionId,
        param_ix: Option<u32>,
        byte_len: Option<u64>,
    ) with Alloc
        ensures self.read_mask.test(region.bit())
        ensures self.write_mask.view() == old(self).write_mask.view()
        ensures self.entries.len() == old(self).entries.len() + 1usize
    {
        self.read_mask.set(region.bit());
        self.entries.push(FootprintEntry {
            region,
            param_ix,
            access: RegionAccess::ReadOnly,
            byte_len,
        });
    }

    /// Merges a direct callee's footprint into `self` (unioning `write_mask`, `read_mask`, and
    /// `calls_extern`).
    pub fn merge_callee(&mut self, callee: &CalleeFootprint) with Alloc
        ensures forall b: u32 {
            callee.write_mask.test(b) ==> self.write_mask.test(b)
        }
    {
        self.write_mask = self.write_mask.union(&callee.write_mask);
        self.read_mask = self.read_mask.union(&callee.read_mask);
        if callee.writes_indirect_ret {
            self.writes_indirect_ret = true;
        }
        if callee.calls_extern {
            self.calls_extern = true;
        }
        for i in 0usize..callee.entries.len() {
            let entry = callee.entries[i];
            if !self.entries.contains(&entry) {
                self.entries.push(entry);
            }
        }
    }

    /// Whether caller region `region` is guaranteed preserved across a call to this callee ((5)`).
    pub open fn preserves_region(&self, region: RegionId) -> (ok: bool)
        ensures ok <==> !self.write_mask.test(region.bit())
    {
        !self.write_mask.test(region.bit())
    }

    /// Computes the packed caller `RegionFacts` bitset surviving a call to `self`
    /// (`bits_diff(caller_mask, self.write_mask)`, mirroring `Machine.mir_call_footprint_frame_sound`).
    pub fn surviving_facts(&self, caller_mask: &BitSet) -> (surv: BitSet) with Alloc
        ensures surv.view() == bits_diff(caller_mask.view(), self.write_mask.view())
    {
        let mut limbs: Vec<u64> = Vec::with_capacity(caller_mask.limbs.len());
        for i in 0usize..caller_mask.limbs.len() {
            let kill_limb = match self.write_mask.limbs.get(i) {
                Option::Some(w) => *w,
                Option::None => 0u64,
            };
            limbs.push(caller_mask.limbs[i] & (!kill_limb));
        }
        while !limbs.is_empty() && limbs[limbs.len() - 1usize] == 0u64
            invariant limbs.len() <= caller_mask.limbs.len()
            decreases limbs.len()
        {
            let _ = limbs.pop();
        }
        BitSet { limbs }
    }

    /// Clones `self.write_mask` for insertion into `ir::prog::MachIface.footprint`.
    pub fn to_mach_iface_mask(&self) -> (mask: BitSet) with Alloc
        ensures mask.view() == self.write_mask.view()
    {
        self.write_mask.clone()
    }
}

/// Binary-searches `fun_entries` for `target` and returns its dense index when defined.
fn find_fun_index(
    fun_entries: &[(FunId, ir::fun::FunArena<MirDX>)],
    target: FunId,
) -> Option<usize> {
    let mut lo: usize = 0usize;
    let mut hi: usize = fun_entries.len();
    while lo < hi
        invariant lo <= hi && hi <= fun_entries.len()
        decreases hi - lo
    {
        let mid = lo + ((hi - lo) / 2usize);
        let fid = fun_entries[mid].0;
        if fid == target {
            return Option::Some(mid);
        } else if fid < target {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    Option::None
}

/// Computes fixed-point `CalleeFootprint` descriptors for every function in `prog`, consulting
/// `extern_ifaces` for imported extern footprints.
pub fn compute_prog_footprints(
    prog: &ProgArena<MirDX>,
    extern_ifaces: &MachIfaces,
) -> (fps: Tree<FunId, CalleeFootprint>) with Alloc
    requires tree_entries_sorted(prog.funs.view())
    ensures tree_entries_sorted(fps.view()) && fps.len() == prog.fun_count()
{
    let fun_entries = prog.funs.as_slice();
    let n = fun_entries.len();
    let mut cur: Vec<CalleeFootprint> = Vec::with_capacity(n);
    let mut call_edges: Vec<Vec<usize>> = Vec::with_capacity(n);

    // Seed each function with its own declared footprint, local memory ops, and direct call edges.
    for fi in 0usize..n
        invariant cur.len() == fi && call_edges.len() == fi
    {
        let f = &fun_entries[fi].1;
        let mut fp = CalleeFootprint::pure();
        fp.write_mask = f.spec.footprint.clone();
        let mut edges: Vec<usize> = Vec::new();
        let blks = f.blocks.as_slice();
        for bi in 0usize..blks.len() {
            let blk = &blks[bi].1;
            for ai in 0usize..blk.body.len() {
                match &blk.body[ai].0 {
                    Inst::Op(op, _) => match *op {
                        MirOpX::Store(ty_ix) | MirOpX::SetField(ty_ix) => {
                            fp.add_write(RegionId::new(ty_ix), Option::None, Option::None);
                        }
                        MirOpX::Load(ty_ix) | MirOpX::SliceOf(ty_ix) => {
                            fp.add_read(RegionId::new(ty_ix), Option::None, Option::None);
                        }
                        MirOpX::Update | MirOpX::UpdateU => {
                            fp.add_write(RegionId::new(0u32), Option::None, Option::None);
                        }
                        MirOpX::Index | MirOpX::IndexU => {
                            fp.add_read(RegionId::new(0u32), Option::None, Option::None);
                        }
                        _ => {}
                    },
                    Inst::Call(callee, _) => match *callee {
                        Callee::Direct(cid) => {
                            match find_fun_index(fun_entries, cid) {
                                Option::Some(c_idx) => {
                                    if !edges.contains(&c_idx) {
                                        edges.push(c_idx);
                                    }
                                }
                                Option::None => {
                                    if let Option::Some(mi) = extern_ifaces.get(cid) {
                                        fp.write_mask = fp.write_mask.union(&mi.footprint);
                                    }
                                }
                            }
                        }
                        Callee::Extern(eid) => {
                            fp.calls_extern = true;
                            let ext_fid = FunId::from_raw(eid.raw());
                            if let Option::Some(mi) = extern_ifaces.get(ext_fid) {
                                fp.write_mask = fp.write_mask.union(&mi.footprint);
                            }
                        }
                    },
                    Inst::CallInd(_, _) => {
                        // Conservatively inherit all known extern interface footprints.
                        let ext_slice = extern_ifaces.as_slice();
                        for ei in 0usize..ext_slice.len() {
                            fp.write_mask = fp.write_mask.union(&ext_slice[ei].1.footprint);
                        }
                    }
                }
            }
            match &blk.term {
                Term::TailCall(callee, _) => match *callee {
                    Callee::Direct(cid) => match find_fun_index(fun_entries, cid) {
                        Option::Some(c_idx) => {
                            if !edges.contains(&c_idx) {
                                edges.push(c_idx);
                            }
                        }
                        Option::None => {
                            if let Option::Some(mi) = extern_ifaces.get(cid) {
                                fp.write_mask = fp.write_mask.union(&mi.footprint);
                            }
                        }
                    },
                    Callee::Extern(eid) => {
                        fp.calls_extern = true;
                        let ext_fid = FunId::from_raw(eid.raw());
                        if let Option::Some(mi) = extern_ifaces.get(ext_fid) {
                            fp.write_mask = fp.write_mask.union(&mi.footprint);
                        }
                    }
                },
                _ => {}
            }
        }
        cur.push(fp);
        call_edges.push(edges);
    }

    // Monotone relaxation across the N-node call graph reaches the least fixed point in <= N passes.
    for _round in 0usize..n {
        let mut changed = false;
        for fi in 0usize..n {
            let mut merged = cur[fi].clone();
            let prev_w = merged.write_mask.clone();
            let prev_r = merged.read_mask.clone();
            let prev_ext = merged.calls_extern;
            let prev_ind = merged.writes_indirect_ret;
            let edges = &call_edges[fi];
            for ei in 0usize..edges.len() {
                let c_idx = edges[ei];
                merged.merge_callee(&cur[c_idx]);
            }
            if merged.write_mask != prev_w
                || merged.read_mask != prev_r
                || merged.calls_extern != prev_ext
                || merged.writes_indirect_ret != prev_ind
            {
                changed = true;
                cur[fi] = merged;
            }
        }
        if !changed {
            break;
        }
    }

    let mut out_entries: Vec<(FunId, CalleeFootprint)> = Vec::with_capacity(n);
    for fi in 0usize..n
        invariant out_entries.len() == fi
    {
        out_entries.push((fun_entries[fi].0, cur[fi].clone()));
    }
    Tree::from_sorted(out_entries)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// A pure `CalleeFootprint::pure()` preserves every caller region bit.
#[simp]
pub law pure_footprint_preserves_every_region(r: RegionId)
    ensures CalleeFootprint::pure().preserves_region(r)
    by crush([CalleeFootprint::pure::ensures(), CalleeFootprint::preserves_region, BitSet::test]);

/// Unchanged MIR states satisfy `mir_footprint_frame` for every footprint mask.
#[simp]
pub law mir_footprint_frame_id(fp: Nat, st: MirSt)
    ensures mir_footprint_frame(fp, st, st)
    by crush([mir_footprint_frame_refl(fp, st)]);
