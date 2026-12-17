//! Transitive cone-of-influence variable slicing (`compiler/model/slice.tl`).
//!
//! Implements cone-of-influence variable and context slicing for proof obligations:
//! - Given a target site condition `c_k` and its active dominator-tree context conjuncts `f::ctx_j`,
//!   computes the minimal transitive closure of region variables `x`: starting from the variables
//!   read by `c_k`, repeatedly adds all variables appearing in any active context conjunct that
//!   shares at least one variable with the current cone.
//! - Drops every unrelated region variable and every disjoint context conjunct from both the
//!   stated kernel obligation `forall x: _ { .. ==> c_k(x) }` and the tactic's `LocalCtx`, keeping
//!   tactic search and proof terms small even in large functions with hundreds of locals.

use crate::dom::{CtxConjunct, DomCtxForest, dom_ctx_forest_linear};
use crate::shape::{BlockPlacement, JoinKind, RegionShape};
use ir::dialect::BitSet;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::arena::{FVarId, TermArena, TermId, TermNode};

// ---- Region Variable Identification & Dependence Vectors --------------------------------------------

/// Canonical identity of a variable visible inside an acyclic `RegionShape`.
pub enum VarRef {
    /// Entry parameter slot `k` of the enclosing function or loop-head region.
    RegionParam(u32),
    /// Pre-state `old(p)` snapshot parameter slot `k`.
    OldSnapshot(u32),
    /// Interior block parameter `(block_id, param_idx)` inside the region.
    BlockParam { block_id: u32, param_idx: u32 },
    /// Flattened straight-line instruction output `(block_id, res_idx)` inside the region.
    InstRes { block_id: u32, res_idx: u32 },
}

impl VarRef {
    /// Canonical discriminant tag (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            VarRef::RegionParam(_) => 0u8,
            VarRef::OldSnapshot(_) => 1u8,
            VarRef::BlockParam { .. } => 2u8,
            VarRef::InstRes { .. } => 3u8,
        }
    }
}

impl Copy for VarRef {
    open(pub) fn copy(&self) -> (r: VarRef)
        ensures r == *self
    {
        match self {
            VarRef::RegionParam(k) => VarRef::RegionParam(*k),
            VarRef::OldSnapshot(k) => VarRef::OldSnapshot(*k),
            VarRef::BlockParam { block_id, param_idx } => VarRef::BlockParam {
                block_id: *block_id,
                param_idx: *param_idx,
            },
            VarRef::InstRes { block_id, res_idx } => VarRef::InstRes {
                block_id: *block_id,
                res_idx: *res_idx,
            },
        }
    }
}

impl Clone for VarRef {
    open(pub) fn clone(&self) -> (c: VarRef)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for VarRef {
    open(pub) fn eq(&self, other: &VarRef) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (VarRef::RegionParam(a), VarRef::RegionParam(b)) => *a == *b,
            (VarRef::OldSnapshot(a), VarRef::OldSnapshot(b)) => *a == *b,
            (
                VarRef::BlockParam { block_id: a1, param_idx: a2 },
                VarRef::BlockParam { block_id: b1, param_idx: b2 },
            ) => *a1 == *b1 && *a2 == *b2,
            (
                VarRef::InstRes { block_id: a1, res_idx: a2 },
                VarRef::InstRes { block_id: b1, res_idx: b2 },
            ) => *a1 == *b1 && *a2 == *b2,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([VarRef::eq]);
}

/// Dense table assigning every variable in a region a compact index `0..vars.len()` for `BitSet` slicing.
pub struct RegionVarTable {
    /// Region ordinal matching `RegionShape.region_id`.
    pub region_id: u32,
    /// Ordered region variables indexed `0..vars.len()`.
    pub vars: Vec<VarRef>,
}

impl Drop for RegionVarTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RegionVarTable { region_id: _, vars } = self;
        let _ = vars;
    }
}

impl RegionVarTable {
    /// Total number of distinct variables tracked in this region.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.vars.view().len()
    {
        self.vars.len()
    }
}

/// Precomputed variable footprint of one `CtxConjunct` inside a `RegionVarTable`.
pub struct ConjunctVarDeps {
    /// Conjunct index matching `CtxConjunct.conjunct_id`.
    pub conjunct_id: u32,
    /// BitSet of dense region variable indices read by this conjunct.
    pub vars: BitSet,
    /// True when this conjunct is ground (reads zero region variables; e.g. `false` or a closed fact).
    pub is_ground: bool,
}

impl Drop for ConjunctVarDeps {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ConjunctVarDeps { conjunct_id: _, vars, is_ground: _ } = self;
        let _ = vars;
    }
}

/// Output of transitive cone-of-influence slicing for one obligation site.
pub struct SlicedSite {
    /// Dense variable indices kept in the obligation's `forall x` telescope (strictly sorted).
    pub kept_vars: Vec<u32>,
    /// BitSet mirror of `kept_vars`.
    pub kept_var_mask: BitSet,
    /// Active dominator-context conjunct indices intersecting the cone (strictly sorted).
    pub kept_conjuncts: Vec<u32>,
    /// Number of unrelated region variables eliminated by slicing.
    pub dropped_var_count: usize,
    /// Number of disjoint dominator-context conjuncts eliminated by slicing.
    pub dropped_conjunct_count: usize,
}

impl Drop for SlicedSite {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SlicedSite {
            kept_vars,
            kept_var_mask,
            kept_conjuncts,
            dropped_var_count: _,
            dropped_conjunct_count: _,
        } = self;
        let _ = (kept_vars, kept_var_mask, kept_conjuncts);
    }
}

/// Telemetry summary of cone-of-influence slicing across a region or function.
pub struct SliceStats {
    /// Number of obligation sites sliced.
    pub sites_sliced: usize,
    /// Sum of kept variables across all sliced sites.
    pub total_kept_vars: usize,
    /// Sum of dropped variables across all sliced sites.
    pub total_dropped_vars: usize,
    /// Sum of kept context conjuncts across all sliced sites.
    pub total_kept_conjuncts: usize,
    /// Sum of dropped context conjuncts across all sliced sites.
    pub total_dropped_conjuncts: usize,
}

impl Copy for SliceStats {
    open(pub) fn copy(&self) -> (r: SliceStats)
        ensures r == *self
    {
        SliceStats {
            sites_sliced: self.sites_sliced,
            total_kept_vars: self.total_kept_vars,
            total_dropped_vars: self.total_dropped_vars,
            total_kept_conjuncts: self.total_kept_conjuncts,
            total_dropped_conjuncts: self.total_dropped_conjuncts,
        }
    }
}

impl Clone for SliceStats {
    open(pub) fn clone(&self) -> (c: SliceStats)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Specifications for Transitive Cone Closure -----------------------------------------------

/// Ghost predicate: `bit_in_nat(mask, idx)` holds iff bit `idx` is set in packed `Nat` bitset `mask`.
pub open(pub) ghost fn bit_in_nat(mask: Nat, idx: Nat) -> bool {
    (mask / 2.pow(idx)) % 2 == 1
}

/// Ghost predicate: `a` is a subset of `b` over variable indices `0..var_count`.
pub open(pub) ghost fn bitmask_subset(a: Nat, b: Nat, var_count: Nat) -> Prop {
    forall v: Nat { (v < var_count && bit_in_nat(a, v)) ==> bit_in_nat(b, v) }
}

/// Ghost predicate: two variable bitmasks share at least one variable in `0..var_count`.
pub open(pub) ghost fn bitmasks_overlap(a: Nat, b: Nat, var_count: Nat) -> Prop {
    exists v: Nat { v < var_count && bit_in_nat(a, v) && bit_in_nat(b, v) }
}

/// Ghost fixed-point closure invariant of cone-of-influence slicing:
/// 1. Every variable read by the target condition `target_vars` is in `cone_vars`;
/// 2. Whenever an active context conjunct `conj_vars[i]` shares any variable with `cone_vars`,
///    ALL variables of `conj_vars[i]` are contained in `cone_vars`.
pub open(pub) ghost fn cone_closed_spec(
    target_vars: Nat,
    conj_vars: Seq<Nat>,
    cone_vars: Nat,
    var_count: Nat,
) -> Prop {
    bitmask_subset(target_vars, cone_vars, var_count)
        && forall i: Nat {
            (i < conj_vars.len() && bitmasks_overlap(conj_vars.index_at(i), cone_vars, var_count))
                ==> bitmask_subset(conj_vars.index_at(i), cone_vars, var_count)
        }
}

// ---- Internal Slicing Helpers -----------------------------------------------------------------------

fn find_var_index(var_table: &RegionVarTable, target: VarRef) -> Option<u32> {
    for i in 0usize..var_table.vars.len() {
        if var_table.vars[i].eq(&target) {
            return Option::Some(u32::truncate(i));
        }
    }
    Option::None
}

fn match_fvar_to_var_index(var_table: &RegionVarTable, fv: FVarId) -> Option<u32> {
    let raw = fv.index();
    let tag = raw >> 30u32;
    let payload = raw & 0x3fff_ffffu32;
    if tag == 0u32 {
        if let Option::Some(idx) = find_var_index(var_table, VarRef::RegionParam(payload)) {
            return Option::Some(idx);
        }
        if (payload as usize) < var_table.vars.len() {
            return Option::Some(payload);
        }
        Option::None
    } else if tag == 1u32 {
        find_var_index(var_table, VarRef::OldSnapshot(payload))
    } else if tag == 2u32 {
        let block_id = payload >> 14u32;
        let idx_part = payload & 0x0000_3fffu32;
        if let Option::Some(idx) = find_var_index(
            var_table,
            VarRef::InstRes { block_id, res_idx: idx_part },
        ) {
            return Option::Some(idx);
        }
        find_var_index(
            var_table,
            VarRef::BlockParam { block_id, param_idx: idx_part },
        )
    } else {
        Option::None
    }
}

fn bitsets_overlap_within(a: &BitSet, b: &BitSet, var_count: usize) -> bool {
    let min_limbs = if a.limbs.len() <= b.limbs.len() {
        a.limbs.len()
    } else {
        b.limbs.len()
    };
    let full_words = var_count / 64usize;
    let rem_bits = var_count % 64usize;
    for wi in 0usize..min_limbs {
        let masked = if wi < full_words {
            a.limbs[wi] & b.limbs[wi]
        } else if wi == full_words && rem_bits > 0usize {
            let tail_mask = (1u64 << u32::truncate(rem_bits)) - 1u64;
            (a.limbs[wi] & b.limbs[wi]) & tail_mask
        } else {
            0u64
        };
        if masked != 0u64 {
            return true;
        }
    }
    false
}

fn sort_u32_ascending(xs: &mut Vec<u32>) {
    let n = xs.len();
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            invariant j <= i && i < xs.len()
            decreases j
        {
            if xs[j - 1usize] > xs[j] {
                xs.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
}

// ---- Slicing Entry Points ---------------------------------------------------------------------------

/// Builds the dense `RegionVarTable` enumerating every parameter and instruction output in `region`.
pub fn build_region_var_table(region: &RegionShape) -> (tab: RegionVarTable) with Alloc + Steps
    ensures tab.region_id == region.region_id
{
    Steps::tick(1u64);
    let mut vars: Vec<VarRef> = Vec::new();
    if let Option::Some(lsig) = &region.loop_sig {
        for i in 0usize..lsig.fn_params.len() {
            vars.push(VarRef::RegionParam(lsig.fn_params[i].core_slot));
        }
        for i in 0usize..lsig.old_snapshots.len() {
            vars.push(VarRef::OldSnapshot(lsig.old_snapshots[i].core_slot));
        }
        for i in 0usize..lsig.loop_locals.len() {
            vars.push(VarRef::RegionParam(lsig.loop_locals[i].core_slot));
        }
    }
    for i in 0usize..region.rpo_blocks.len() {
        let blk_id = region.rpo_blocks[i];
        if i < region.placements.len() {
            if let BlockPlacement::Interior(JoinKind::MultiPredLetBind { param_count, .. }) =
                region.placements[i]
            {
                for k in 0usize..param_count {
                    vars.push(VarRef::BlockParam {
                        block_id: blk_id,
                        param_idx: u32::truncate(k),
                    });
                }
            }
        }
    }
    RegionVarTable {
        region_id: region.region_id,
        vars,
    }
}

/// Extracts the variable-footprint `BitSet` of a kernel term `term` against `var_table`.
pub fn collect_term_var_mask(
    arena: &TermArena,
    var_table: &RegionVarTable,
    term: TermId,
) -> (mask: BitSet) with Alloc + Steps
    requires arena.has_term(term)
    ensures true
{
    Steps::tick(1u64);
    let mut mask = BitSet::empty();
    if !arena.has_fvar(term) && arena.loose_bvar_bound(term) == 0u32 {
        return mask;
    }

    let mut visited: HashMap<TermId, bool> = HashMap::new();
    let mut work_term: Vec<TermId> = Vec::new();
    let mut work_depth: Vec<u32> = Vec::new();
    work_term.push(term);
    work_depth.push(0u32);

    let mut fuel: usize = arena.term_count().saturating_mul(2usize).saturating_add(4usize);
    while work_term.len() > 0usize && fuel > 0usize
        invariant work_term.len() == work_depth.len()
        decreases fuel
    {
        fuel -= 1usize;
        Steps::tick(1u64);
        let cur = match work_term.pop() {
            Option::Some(t) => t,
            Option::None => break,
        };
        let depth = match work_depth.pop() {
            Option::Some(d) => d,
            Option::None => break,
        };
        if !arena.has_term(cur) {
            continue;
        }
        // O(1) short-circuit on subtrees with neither FVars nor loose BVars above `depth`.
        if !arena.has_fvar(cur) && arena.loose_bvar_bound(cur) <= depth {
            continue;
        }
        if depth == 0u32 && visited.contains_key(&cur) {
            continue;
        }
        if depth == 0u32 {
            let _ = visited.insert(cur, true);
        }

        match arena.term_node(cur) {
            TermNode::FVar(fv) => {
                if let Option::Some(idx) = match_fvar_to_var_index(var_table, fv) {
                    mask.set(idx);
                }
            }
            TermNode::BVar(b) => {
                if b >= depth {
                    let free_idx = b - depth;
                    if (free_idx as usize) < var_table.vars.len() {
                        mask.set(free_idx);
                    }
                }
            }
            TermNode::App { fun, arg } => {
                work_term.push(fun);
                work_depth.push(depth);
                work_term.push(arg);
                work_depth.push(depth);
            }
            TermNode::Lam { bi: _, dom, body } | TermNode::ForallE { bi: _, dom, body } => {
                work_term.push(dom);
                work_depth.push(depth);
                work_term.push(body);
                work_depth.push(depth.saturating_add(1u32));
            }
            TermNode::LetE { ty, val, body } => {
                work_term.push(ty);
                work_depth.push(depth);
                work_term.push(val);
                work_depth.push(depth);
                work_term.push(body);
                work_depth.push(depth.saturating_add(1u32));
            }
            TermNode::Proj { struct_name: _, field_idx: _, expr } => {
                work_term.push(expr);
                work_depth.push(depth);
            }
            TermNode::Sort(_)
            | TermNode::Const { .. }
            | TermNode::NatLit(_)
            | TermNode::StrLit(_) => {}
        }
    }

    mask
}

/// Precomputes `ConjunctVarDeps` for every conjunct in `forest.conjuncts` in one linear pass.
pub fn compute_conjunct_deps(
    arena: &TermArena,
    var_table: &RegionVarTable,
    forest: &DomCtxForest,
) -> (deps: Vec<ConjunctVarDeps>) with Alloc + Steps
    requires dom_ctx_forest_linear(forest)
    ensures deps.len() == forest.conjuncts.len()
{
    Steps::tick(1u64);
    let n = forest.conjuncts.len();
    let mut deps: Vec<ConjunctVarDeps> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant deps.len() == i
    {
        let c = &forest.conjuncts[i];
        let vars = if arena.has_term(c.prop_term) {
            collect_term_var_mask(arena, var_table, c.prop_term)
        } else {
            BitSet::empty()
        };
        let is_ground = vars.is_empty();
        deps.push(ConjunctVarDeps {
            conjunct_id: c.conjunct_id,
            vars,
            is_ground,
        });
    }
    deps
}

/// Computes the minimal transitive cone-of-influence `SlicedSite` for target variable mask
/// `target_vars` against active dominator-context conjuncts `active_conjunct_ids`.
pub fn slice_obligation_site(
    var_table: &RegionVarTable,
    conj_deps: &[ConjunctVarDeps],
    active_conjunct_ids: &[u32],
    target_vars: &BitSet,
) -> (sliced: SlicedSite) with Alloc + Steps
    requires forall i in 0usize..active_conjunct_ids.len() {
        (active_conjunct_ids[i] as usize) < conj_deps.len()
    }
    ensures sliced.kept_vars.len() + sliced.dropped_var_count == var_table.len()
    ensures sliced.kept_conjuncts.len() + sliced.dropped_conjunct_count == active_conjunct_ids.len()
    ensures bitmask_subset(target_vars.view(), sliced.kept_var_mask.view(), var_table.len() as Nat)
{
    Steps::tick(1u64);
    let var_count = var_table.len();
    let active_count = active_conjunct_ids.len();

    let mut cone_mask = target_vars.clone();
    let mut kept_flags: Vec<bool> = Vec::filled(active_count, false);

    // Fixed-point transitive cone closure: each round adds at least one active conjunct,
    // so at most `active_count + 1` iterations can occur.
    let mut rounds_left: usize = active_count.saturating_add(1usize);
    while rounds_left > 0usize
        invariant kept_flags.len() == active_count
        invariant bitmask_subset(target_vars.view(), cone_mask.view(), var_count as Nat)
        decreases rounds_left
    {
        rounds_left -= 1usize;
        Steps::tick(1u64);
        let mut changed = false;
        for i in 0usize..active_count
            invariant kept_flags.len() == active_count
            invariant bitmask_subset(target_vars.view(), cone_mask.view(), var_count as Nat)
        {
            if !kept_flags[i] {
                let cid = active_conjunct_ids[i] as usize;
                let dep = &conj_deps[cid];
                if bitsets_overlap_within(&dep.vars, &cone_mask, var_count) {
                    kept_flags.update(i, |f| {
                        *f = true;
                    });
                    cone_mask = cone_mask.union(&dep.vars);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Collect strictly sorted kept variable indices `0..var_count`.
    let mut kept_vars: Vec<u32> = Vec::new();
    for v in 0usize..var_count
        invariant kept_vars.len() <= v
    {
        let vu = u32::truncate(v);
        if cone_mask.test(vu) {
            kept_vars.push(vu);
        }
    }
    let dropped_var_count = var_count - kept_vars.len();

    // Collect kept active conjunct IDs in strictly sorted order.
    let mut kept_conjuncts: Vec<u32> = Vec::new();
    for i in 0usize..active_count
        invariant kept_conjuncts.len() <= i
    {
        if kept_flags[i] {
            kept_conjuncts.push(active_conjunct_ids[i]);
        }
    }
    sort_u32_ascending(&mut kept_conjuncts);
    let dropped_conjunct_count = active_count - kept_conjuncts.len();

    SlicedSite {
        kept_vars,
        kept_var_mask: cone_mask,
        kept_conjuncts,
        dropped_var_count,
        dropped_conjunct_count,
    }
}

// ---- Slicing Correctness Laws -----------------------------------------------------------------------

/// Every variable directly read by the target condition `c_k` is preserved in any valid cone.
#[simp]
pub law target_vars_always_in_cone(
    target_vars: Nat,
    conj_vars: Seq<Nat>,
    cone_vars: Nat,
    var_count: Nat,
)
    requires cone_closed_spec(target_vars, conj_vars, cone_vars, var_count)
    ensures bitmask_subset(target_vars, cone_vars, var_count)
    by crush([cone_closed_spec]);

/// Bitmask inclusion is reflexive.
#[simp]
pub law bitmask_subset_refl(mask: Nat, var_count: Nat)
    ensures bitmask_subset(mask, mask, var_count)
    by crush([bitmask_subset]);

/// An empty target (`target_vars == 0`) with empty cone (`cone_vars == 0`) trivially satisfies
/// transitive cone closure, keeping zero unrelated variables.
pub law empty_target_keeps_zero_unrelated_vars(conj_vars: Seq<Nat>, var_count: Nat)
    ensures cone_closed_spec(0, conj_vars, 0, var_count)
    by crush([cone_closed_spec, bitmask_subset, bitmasks_overlap, bit_in_nat]);
