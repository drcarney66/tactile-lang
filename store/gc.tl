//! Mark-and-sweep garbage collector over the 12-kind content-addressed store (`store/gc.tl`).
//!
//! Implements reachable-closure marking from all active named GC roots (`store/roots.tl`) plus
//! caller-supplied transient roots, followed by unreachable-object sweeping over `StoreAdmin`
//! (`std/tools/store.tl::GcStats`).
//!
//! Proves on the ghost `StoreModel` that mark-and-sweep (`gc_sweep_spec(store, live)`) preserves:
//! - every rooted object and every transitively reachable dependency;
//! - store-wide BLAKE3 content-addressing well-formedness (`store_well_formed`);
//! - strict deletion soundness (only unreachable objects are ever reclaimed).
//!
//! All trait implementations are written by hand without `#[derive]`.

use crate::closure::{DEFAULT_MAX_CLOSURE_NODES, DepGraph, reachable_in_steps, roots_subset_reachable};
use crate::objects::{
    GcStats, Store, StoreAdmin, StoreError, StoreModel, store_well_formed,
};
use crate::roots::{RootSet, load_root_set};
use crate::schema::{ObjectKey, ObjectKind};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::spec::map::Map;
use std::spec::set::Set;
use tactics_api::attrs::simp;

// ---- GC policy, mark result, and sweep report -------------------------------------------------------

/// Configuration controlling mark-and-sweep garbage collection (`store/gc.tl`).
pub struct GcPolicy {
    /// When `true`, computes full `GcReport` statistics without deleting any object from disk.
    pub dry_run: bool,
    /// Upper bound on reachable nodes visited during the mark phase.
    pub max_mark_nodes: usize,
    /// When `true`, retains `ObjectKind::ProofFailure` cache entries even when unrooted.
    pub retain_proof_failures: bool,
    /// When `true`, aborts sweep with `StoreError::NotFound` if the mark phase observed any
    /// dangling dependency reference, preventing destructive cleanup on a damaged store.
    pub abort_on_dangling_ref: bool,
}

impl Copy for GcPolicy {
    open(pub) fn copy(&self) -> (r: GcPolicy)
        ensures r == *self
    {
        GcPolicy {
            dry_run: self.dry_run,
            max_mark_nodes: self.max_mark_nodes,
            retain_proof_failures: self.retain_proof_failures,
            abort_on_dangling_ref: self.abort_on_dangling_ref,
        }
    }
}

impl Clone for GcPolicy {
    open(pub) fn clone(&self) -> (c: GcPolicy)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for GcPolicy {
    open(pub) fn eq(&self, other: &GcPolicy) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.dry_run == other.dry_run
            && self.max_mark_nodes == other.max_mark_nodes
            && self.retain_proof_failures == other.retain_proof_failures
            && self.abort_on_dangling_ref == other.abort_on_dangling_ref
    }
    law eq_spec(a, b) by crush([GcPolicy::eq]);
}

impl GcPolicy {
    /// Standard live mark-and-sweep policy: deletes unreachable objects (including stale proof
    /// failures) and aborts if dangling references are encountered.
    pub open(pub) fn default_live() -> (p: GcPolicy)
        ensures !p.dry_run && p.abort_on_dangling_ref && p.max_mark_nodes == DEFAULT_MAX_CLOSURE_NODES
    {
        GcPolicy {
            dry_run: false,
            max_mark_nodes: DEFAULT_MAX_CLOSURE_NODES,
            retain_proof_failures: false,
            abort_on_dangling_ref: true,
        }
    }

    /// Non-destructive dry-run policy measuring reclaimable objects and bytes without deleting.
    pub open(pub) fn dry_run_default() -> (p: GcPolicy)
        ensures p.dry_run && p.max_mark_nodes == DEFAULT_MAX_CLOSURE_NODES
    {
        GcPolicy {
            dry_run: true,
            max_mark_nodes: DEFAULT_MAX_CLOSURE_NODES,
            retain_proof_failures: false,
            abort_on_dangling_ref: false,
        }
    }
}

/// Output of the GC mark phase starting from all active named roots plus extra roots.
pub struct MarkResult {
    /// Every reachable `ObjectKey` marked live during traversal (deduplicated).
    pub reachable: Vec<ObjectKey>,
    /// Any `(parent, missing_dep)` dangling edges observed while traversing live objects.
    pub missing_refs: Vec<(ObjectKey, ObjectKey)>,
    /// Marked live object count per `ObjectKind` indexed by `(kind.tag_byte() - 1) as usize`.
    pub marked_by_kind: [u64; 12],
}

impl Drop for MarkResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MarkResult { reachable, missing_refs, marked_by_kind: _ } = self;
        let _ = (reachable, missing_refs);
    }
}

/// Detailed report produced by mark-and-sweep garbage collection (`run_gc`).
pub struct GcReport {
    /// Aggregate kept/removed object counts and reclaimed byte total (`std/tools/store.tl::GcStats`).
    pub stats: GcStats,
    /// Per-`ObjectKind` removed object counts indexed by `(kind.tag_byte() - 1) as usize`.
    pub removed_by_kind: [u64; 12],
    /// Count of dangling dependency edges encountered during mark.
    pub dangling_refs_seen: u64,
    /// Mirrors `GcPolicy::dry_run` (`true` iff no on-disk objects were deleted).
    pub dry_run: bool,
}

impl Copy for GcReport {
    fn copy(&self) -> (r: GcReport)
        ensures r == *self
    {
        GcReport {
            stats: self.stats.copy(),
            removed_by_kind: self.removed_by_kind.copy(),
            dangling_refs_seen: self.dangling_refs_seen,
            dry_run: self.dry_run,
        }
    }
}

impl Clone for GcReport {
    fn clone(&self) -> (c: GcReport)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost mark-and-sweep specification -------------------------------------------------------------

/// Ghost live-set computed by bounded reachability from `roots` inside `graph`.
pub open(pub) ghost fn gc_live_set(
    graph: DepGraph,
    roots: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
    steps: Nat,
) -> Set<ObjectKey> {
    reachable_in_steps(graph, roots, nodes, steps)
}

/// Ghost sweep operation restricting `store` strictly to the marked `live` object set.
pub open(pub) ghost fn gc_sweep_spec(store: StoreModel, live: Set<ObjectKey>) -> StoreModel {
    store.restrict(live)
}

// ---- Exec mark & sweep phases -----------------------------------------------------------------------

/// Marks every object transitively reachable from `roots` and `extra_roots` using `Store::get`.
///
/// Records any dangling dependency references in `MarkResult::missing_refs` rather than silently
/// ignoring them.
pub fn mark_reachable(
    roots: &RootSet,
    extra_roots: &[ObjectKey],
    max_nodes: usize,
) -> (r: Result<MarkResult, StoreError>) with Store + Alloc + div
    requires roots.len() <= max_nodes
    ensures match r {
        Result::Ok(m) => m.reachable.len() <= max_nodes,
        Result::Err(_) => true,
    }
{
    let mut visited = HashMap::<ObjectKey, bool>::new();
    let mut worklist = Vec::<ObjectKey>::new();
    let mut reachable = Vec::<ObjectKey>::new();
    let mut missing_refs = Vec::<(ObjectKey, ObjectKey)>::new();
    let mut marked_by_kind: [u64; 12] = splat::<u64, 12>(0u64);

    let root_keys = roots.collect_target_keys();
    for i in 0usize..root_keys.len()
        invariant reachable.len() <= max_nodes
    {
        let k = root_keys[i].copy();
        if !visited.contains_key(&k) {
            if reachable.len() >= max_nodes {
                return Result::Err(StoreError::InvalidRoot);
            }
            let _ = visited.insert(k.copy(), true);
            reachable.push(k.copy());
            let kidx = (k.kind.tag_byte() - 1u8) as usize;
            marked_by_kind[kidx] = marked_by_kind[kidx].saturating_add(1u64);
            worklist.push(k);
        }
    }

    for i in 0usize..extra_roots.len()
        invariant reachable.len() <= max_nodes
    {
        let k = extra_roots[i].copy();
        if !visited.contains_key(&k) {
            if reachable.len() >= max_nodes {
                return Result::Err(StoreError::InvalidRoot);
            }
            let _ = visited.insert(k.copy(), true);
            reachable.push(k.copy());
            let kidx = (k.kind.tag_byte() - 1u8) as usize;
            marked_by_kind[kidx] = marked_by_kind[kidx].saturating_add(1u64);
            worklist.push(k);
        }
    }

    while let Option::Some(cur) = worklist.pop()
        invariant reachable.len() <= max_nodes
    {
        let Option::Some(obj) = Store::get(cur.copy())? else {
            continue;
        };
        for i in 0usize..obj.deps.len()
            invariant reachable.len() <= max_nodes
        {
            let dep = obj.deps[i].copy();
            if !Store::has(dep.copy())? {
                missing_refs.push((cur.copy(), dep));
                continue;
            }
            if !visited.contains_key(&dep) {
                if reachable.len() >= max_nodes {
                    return Result::Err(StoreError::InvalidRoot);
                }
                let _ = visited.insert(dep.copy(), true);
                reachable.push(dep.copy());
                let kidx = (dep.kind.tag_byte() - 1u8) as usize;
                marked_by_kind[kidx] = marked_by_kind[kidx].saturating_add(1u64);
                worklist.push(dep);
            }
        }
    }

    Result::Ok(MarkResult {
        reachable,
        missing_refs,
        marked_by_kind,
    })
}

/// Sweeps every object in `StoreAdmin::list_all_keys` that is absent from `marked.reachable`
/// (respecting `policy.dry_run`, `policy.retain_proof_failures`, and `policy.abort_on_dangling_ref`).
pub fn sweep_unreachable(
    marked: &MarkResult,
    policy: &GcPolicy,
) -> (r: Result<GcReport, StoreError>) with StoreAdmin + Alloc + div
    ensures match r {
        Result::Ok(rep) => rep.dry_run == policy.dry_run
            && rep.dangling_refs_seen == (marked.missing_refs.len() as u64)
            && (policy.abort_on_dangling_ref ==> marked.missing_refs.len() == 0usize),
        Result::Err(_) => true,
    }
{
    if policy.abort_on_dangling_ref && !marked.missing_refs.is_empty() {
        return Result::Err(StoreError::NotFound(marked.missing_refs[0usize].1.copy()));
    }

    let mut live = HashMap::<ObjectKey, bool>::new();
    for i in 0usize..marked.reachable.len() {
        let _ = live.insert(marked.reachable[i].copy(), true);
    }

    let all_keys = StoreAdmin::list_all_keys()?;
    let mut seen = HashMap::<ObjectKey, bool>::new();
    let mut kept_objects: u64 = 0u64;
    let mut removed_objects: u64 = 0u64;
    let mut freed_bytes: u64 = 0u64;
    let mut removed_by_kind: [u64; 12] = splat::<u64, 12>(0u64);

    for i in 0usize..all_keys.len() {
        let k = all_keys[i].copy();
        if seen.contains_key(&k) {
            continue;
        }
        let _ = seen.insert(k.copy(), true);

        let keep = live.contains_key(&k)
            || (policy.retain_proof_failures && k.kind == ObjectKind::ProofFailure);
        if keep {
            kept_objects = kept_objects.saturating_add(1u64);
        } else {
            let kidx = (k.kind.tag_byte() - 1u8) as usize;
            let bytes = if policy.dry_run {
                match StoreAdmin::stat_bytes(k)? {
                    Option::Some(n) => n,
                    Option::None => 0u64,
                }
            } else {
                StoreAdmin::remove_object(k)?
            };
            removed_objects = removed_objects.saturating_add(1u64);
            freed_bytes = freed_bytes.saturating_add(bytes);
            removed_by_kind[kidx] = removed_by_kind[kidx].saturating_add(1u64);
        }
    }

    Result::Ok(GcReport {
        stats: GcStats {
            kept_objects,
            removed_objects,
            freed_bytes,
        },
        removed_by_kind,
        dangling_refs_seen: marked.missing_refs.len() as u64,
        dry_run: policy.dry_run,
    })
}

/// Executes full mark-and-sweep garbage collection from `roots` and `extra_roots` under `policy`.
pub fn run_gc(
    roots: &RootSet,
    extra_roots: &[ObjectKey],
    policy: &GcPolicy,
) -> (r: Result<GcReport, StoreError>) with Store + StoreAdmin + Alloc + div
    requires roots.len() <= policy.max_mark_nodes
    ensures match r {
        Result::Ok(rep) => rep.dry_run == policy.dry_run,
        Result::Err(_) => true,
    }
{
    let marked = mark_reachable(roots, extra_roots, policy.max_mark_nodes)?;
    sweep_unreachable(&marked, policy)
}

/// Loads all persisted named GC roots via `load_root_set` and runs mark-and-sweep GC under `policy`.
pub fn run_gc_all_roots(
    policy: &GcPolicy,
) -> (r: Result<GcReport, StoreError>) with Store + StoreAdmin + Alloc + div
    ensures match r {
        Result::Ok(rep) => rep.dry_run == policy.dry_run,
        Result::Err(_) => true,
    }
{
    let roots = load_root_set()?;
    let empty: [ObjectKey; 0] = [];
    if roots.len() > policy.max_mark_nodes {
        return Result::Err(StoreError::InvalidRoot);
    }
    run_gc(&roots, empty.as_slice(), policy)
}

// ---- Mark-and-sweep soundness laws ------------------------------------------------------------------

/// Every object in `live` keeps its exact `StoreEntry` across `gc_sweep_spec`.
#[simp]
pub law gc_preserves_reachable_entry(
    store: StoreModel,
    live: Set<ObjectKey>,
    key: ObjectKey,
)
    requires live.contains(key)
    ensures gc_sweep_spec(store, live).get(key) == store.get(key)
    by crush([gc_sweep_spec, Map::get_restrict]);

/// Every active root remains present and unchanged after mark-and-sweep GC.
pub law gc_preserves_every_root(
    store: StoreModel,
    graph: DepGraph,
    roots: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
    steps: Nat,
    r: ObjectKey,
)
    requires roots.contains(r)
    ensures gc_sweep_spec(store, gc_live_set(graph, roots, nodes, steps)).get(r) == store.get(r)
    by crush([
        gc_live_set,
        gc_sweep_spec,
        roots_subset_reachable,
        Set::subset_elim,
        Map::get_restrict,
    ]);

/// Any key deleted by `gc_sweep_spec` was strictly outside the marked `live` set.
pub law gc_removes_only_unreachable(
    store: StoreModel,
    live: Set<ObjectKey>,
    key: ObjectKey,
)
    requires store.contains_key(key) && !gc_sweep_spec(store, live).contains_key(key)
    ensures !live.contains(key)
    by crush([gc_sweep_spec, Map::contains_key_def, Map::get_restrict]);

/// Mark-and-sweep GC always produces a submap of the original store.
pub law gc_sweep_is_submap(store: StoreModel, live: Set<ObjectKey>)
    ensures gc_sweep_spec(store, live).submap(store)
    by crush([gc_sweep_spec, Map::submap, Map::contains_key_def, Map::get_restrict]);

/// Mark-and-sweep GC preserves store-wide BLAKE3 content-addressing well-formedness.
pub law gc_preserves_store_well_formed(store: StoreModel, live: Set<ObjectKey>)
    requires store_well_formed(store)
    ensures store_well_formed(gc_sweep_spec(store, live))
    by crush([store_well_formed, gc_sweep_spec, Map::get_restrict]);
