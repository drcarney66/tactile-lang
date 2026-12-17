//! Transitive dependency closure, closure hashing, read-set closure, and
//! closed-body edit-impact queries (`store/closure.tl`).:
//!
//! - Deterministic topological transitive dependency closure (`build_closure`) over `Store`,
//!   producing dependencies before dependents with deterministic `ObjectKey::cmp` tie-breaking;
//! - Whole-unit closure digest (`compute_closure_hash`, `closure_hash_spec`), required
//!   by receipt hits prior to read-set logging;
//! - Normalized per-declaration and per-unit read-set + fired-rule closure
//!   (`ReadSetClosure`, `build_read_set_closure`, `collect_unit_read_set`), recording every
//!   looked-up constant's type, value, or inductive data (including `ReadOutcome::Missing`) and
//!   every fired name-keyed kernel reduction rule;
//! - Reverse-dependency impact analysis (`compute_reverse_dependents`, `closed_body_edit_impact`)
//!   modeling the isolation guarantee: editing a closed body that preserves both its model
//!   and machine interfaces re-keys no caller's model, obligations, or non-inlining certificates.
//!
//! All trait implementations are written by hand without `#[derive]`.

use crate::objects::{Store, StoreError, get_deps};
use crate::schema::{ObjectKey, ObjectKind, encode_u64_le_spec, well_known_tag};
use export::prelude::{NameComponent, StructuredName};
use kernel::receipts::{DeclReceipt, FiredRule, LookupKind, ReadOutcome, ReadSetEntry};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::spec::map::Map;
use std::spec::set::Set;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, blake3_spec};
use tactics_api::attrs::simp;
use tcb::spec::prims::{Digest256, well_known_at};

// ---- Domain-separation constants --------------------------------------------------------------------

/// Domain-separation prefix byte for whole-unit closure digests.
pub const TAG_CLOSURE: u8 = 0x31u8;

/// Domain-separation prefix byte for read-set + fired-rule closure digests.
pub const TAG_READSET: u8 = 0x32u8;

/// Default maximum reachable node count permitted in one closure traversal.
pub const DEFAULT_MAX_CLOSURE_NODES: usize = 1_048_576usize;

// ---- Error & output types ---------------------------------------------------------------------------

/// Error returned while computing a transitive dependency closure.
pub enum ClosureError {
    /// Underlying content-addressed store read error.
    Store(StoreError),
    /// A direct dependency recorded in `parent` was missing from the store.
    MissingDependency {
        /// Object whose dependency header referenced `missing`.
        parent: ObjectKey,
        /// Absent dependency key.
        missing: ObjectKey,
    },
    /// Dependency graph contained a cycle touching `at` (invalid in a content-addressed DAG).
    CycleDetected {
        /// Key where the cycle back-edge was discovered.
        at: ObjectKey,
    },
    /// Reachable closure exceeded the caller-supplied node budget `max_nodes`.
    NodeBudgetExceeded {
        /// Configured upper bound on closure cardinality.
        max_nodes: usize,
    },
}

/// Complete deterministic transitive dependency closure over the 12-kind store.
pub struct DepClosure {
    /// Root keys from which the closure was expanded.
    pub roots: Vec<ObjectKey>,
    /// All reachable `ObjectKey`s in deterministic topological order (dependencies before dependents).
    pub topo_order: Vec<ObjectKey>,
    /// BLAKE3 closure hash over `topo_order`.
    pub closure_hash: Digest,
    /// Per-`ObjectKind` counts indexed by `(kind.tag_byte() - 1) as usize`.
    pub by_kind_counts: [u64; 12],
}

impl Drop for DepClosure {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DepClosure { roots, topo_order, closure_hash: _, by_kind_counts: _ } = self;
        let _ = (roots, topo_order);
    }
}

/// Normalized read-set and fired-rule closure for one declaration or unit.
pub struct ReadSetClosure {
    /// Declaration key (`DeclHash`) or unit key covered by this read-set closure.
    pub subject_key: Digest,
    /// Deduplicated, canonically ordered constant lookups (including `ReadOutcome::Missing`).
    pub entries: Vec<ReadSetEntry>,
    /// Deduplicated, canonically ordered name-keyed kernel reduction rules fired during checking.
    pub fired_rules: Vec<FiredRule>,
    /// Canonical BLAKE3 digest of `(subject_key, entries, fired_rules)`.
    pub read_set_hash: Digest,
}

impl Drop for ReadSetClosure {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReadSetClosure { subject_key: _, entries, fired_rules, read_set_hash: _ } = self;
        let _ = (entries, fired_rules);
    }
}

/// Computed invalidation impact of editing one `Core0Scc` object.
pub struct EditImpact {
    /// Edited `Core0Scc` object key.
    pub changed_scc: ObjectKey,
    /// Whether the function's sealed model interface changed.
    pub model_iface_changed: bool,
    /// Whether the function's sealed machine interface changed.
    pub machine_iface_changed: bool,
    /// Direct and transitive keys invalidated by this edit.
    pub affected_keys: Vec<ObjectKey>,
    /// Certificate keys re-keyed by this edit (own certs + callers that inlined `changed_scc`,
    /// or all callers when `machine_iface_changed`).
    pub rekeyed_certs: Vec<ObjectKey>,
    /// Body-dependent `f::body` law declaration keys re-keyed by this edit.
    pub rekeyed_body_laws: Vec<ObjectKey>,
}

impl Drop for EditImpact {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EditImpact {
            changed_scc: _,
            model_iface_changed: _,
            machine_iface_changed: _,
            affected_keys,
            rekeyed_certs,
            rekeyed_body_laws,
        } = self;
        let _ = (affected_keys, rekeyed_certs, rekeyed_body_laws);
    }
}

// ---- Ghost dependency graph, reachability, and closure-hash specifications --------------------------

/// Abstract ghost dependency graph mapping each `ObjectKey` to its direct dependency sequence.
pub ghost type DepGraph = Map<ObjectKey, Seq<ObjectKey>>;

/// Direct dependency set of a single `ObjectKey` in `graph` (`Set::empty()` if absent).
pub open(pub) ghost fn direct_deps_set(graph: DepGraph, k: ObjectKey) -> Set<ObjectKey> {
    match graph.get(k) {
        Option::Some(ds) => Set::from_seq(ds),
        Option::None => Set::empty(),
    }
}

/// Whether key `dst` is directly referenced by some key `src` in `frontier`.
pub open(pub) ghost fn has_dep_from(graph: DepGraph, frontier: Set<ObjectKey>, dst: ObjectKey) -> Prop {
    exists src: ObjectKey { frontier.contains(src) && direct_deps_set(graph, src).contains(dst) }
}

/// One-step expansion of `current` along direct edges in `graph` over a finite domain `nodes`.
pub open(pub) ghost fn expand_one_step(
    graph: DepGraph,
    current: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
) -> Set<ObjectKey>
    decreases nodes.len()
{
    if nodes.len() == 0 {
        current
    } else {
        let head = nodes.index_at(0);
        let rest = expand_one_step(graph, current, nodes.subrange(1, nodes.len()));
        if current.contains(head) {
            rest.union(direct_deps_set(graph, head))
        } else {
            rest
        }
    }
}

/// Bounded `steps`-hop reachability from `roots` inside `graph` over finite node list `nodes`.
pub open(pub) ghost fn reachable_in_steps(
    graph: DepGraph,
    roots: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
    steps: Nat,
) -> Set<ObjectKey>
    decreases steps
{
    if steps == 0 {
        roots
    } else {
        let prev = reachable_in_steps(graph, roots, nodes, steps - 1);
        expand_one_step(graph, prev, nodes)
    }
}

/// Closure predicate: `s` is closed under direct dependencies in `graph`.
pub open(pub) ghost fn is_closed_under_deps(graph: DepGraph, s: Set<ObjectKey>) -> Prop {
    forall k: ObjectKey { s.contains(k) ==> direct_deps_set(graph, k).subset(s) }
}

/// Topological-order predicate: every dependency of `order[i]` appears strictly before index `i`.
pub open(pub) ghost fn is_topological_order(graph: DepGraph, order: Seq<ObjectKey>) -> Prop {
    forall i: Nat {
        i < order.len() ==> forall d: ObjectKey {
            direct_deps_set(graph, order.index_at(i)).contains(d) ==> exists j: Nat {
                j < i && order.index_at(j) == d
            }
        }
    }
}

/// Canonical byte encoding of an ordered sequence of `ObjectKey`s for closure hashing.
pub open(pub) ghost fn encode_closure_keys_spec(keys: Seq<ObjectKey>, idx: Nat) -> Seq<u8>
    requires idx <= keys.len()
    decreases keys.len() - idx
{
    if idx == keys.len() {
        Seq::empty()
    } else {
        let k = keys.index_at(idx);
        Seq::singleton(k.kind.tag_byte()) ++ k.digest.view() ++ encode_closure_keys_spec(keys, idx + 1)
    }
}

/// Complete canonical closure digest over topologically sorted `keys`.
pub open(pub) ghost fn closure_hash_spec(keys: Seq<ObjectKey>) -> Digest {
    blake3_spec(
        Seq::singleton(TAG_CLOSURE)
            ++ encode_u64_le_spec(keys.len())
            ++ encode_closure_keys_spec(keys, 0),
    )
}

/// Whether editing a closed function's body preserves both sealed interfaces.
pub open(pub) ghost fn sealed_interfaces_preserved(
    old_model_iface: Digest,
    new_model_iface: Digest,
    old_mach_iface: Digest,
    new_mach_iface: Digest,
) -> Prop {
    old_model_iface == new_model_iface && old_mach_iface == new_mach_iface
}

// ---- Internal deterministic sorting, comparison, and hashing helpers --------------------------------

/// Sifts `xs[start]` down within `xs[0..end]` to maintain a max-heap ordered by `ObjectKey::cmp`.
fn sift_down_object_keys(xs: &mut Vec<ObjectKey>, start: usize, end: usize)
    requires start < end && end <= xs.len()
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    loop
        invariant root < end && end <= xs.len() && xs.len() == old(xs).len()
        decreases end - root
    {
        let Option::Some(two_r) = root.checked_mul(2usize) else {
            break;
        };
        let Option::Some(left) = two_r.checked_add(1usize) else {
            break;
        };
        if left >= end {
            break;
        }
        let mut largest = root;
        if xs[largest].cmp(&xs[left]) == Ordering::Less {
            largest = left;
        }
        if let Option::Some(right) = left.checked_add(1usize) {
            if right < end && xs[largest].cmp(&xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
    }
}

/// Deterministic O(n log n) in-place heapsort over `Vec<ObjectKey>` by `ObjectKey::cmp`.
fn sort_object_keys(xs: &mut Vec<ObjectKey>)
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut i = n / 2usize;
    while i > 0usize
        invariant i <= n / 2usize && xs.len() == n
        decreases i
    {
        i -= 1usize;
        sift_down_object_keys(xs, i, n);
    }
    let mut end = n;
    while end > 1usize
        invariant 1usize <= end && end <= n && xs.len() == n
        decreases end
    {
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_object_keys(xs, 0usize, end);
    }
}

/// Component-wise total ordering over `NameComponent` (never flattens names with `.`).
fn cmp_name_component(a: &NameComponent, b: &NameComponent) -> Ordering {
    match (a, b) {
        (NameComponent::Str(sa), NameComponent::Str(sb)) => sa.as_bytes().cmp(sb.as_bytes()),
        (NameComponent::Str(_), NameComponent::Num(_)) => Ordering::Less,
        (NameComponent::Num(_), NameComponent::Str(_)) => Ordering::Greater,
        (NameComponent::Num(na), NameComponent::Num(nb)) => na.cmp(nb),
    }
}

/// Component-wise total ordering over hierarchical `StructuredName`s (never flattens with `.`).
fn cmp_structured_name(a: &StructuredName, b: &StructuredName) -> Ordering {
    let min_len = if a.components.len() < b.components.len() {
        a.components.len()
    } else {
        b.components.len()
    };
    for i in 0usize..min_len {
        let ord = cmp_name_component(&a.components[i], &b.components[i]);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    a.components.len().cmp(&b.components.len())
}

fn lookup_kind_tag(k: LookupKind) -> u8 {
    match k {
        LookupKind::ConstType => 1u8,
        LookupKind::ConstValue => 2u8,
        LookupKind::InductiveData => 3u8,
    }
}

fn cmp_read_outcome(a: &ReadOutcome, b: &ReadOutcome) -> Ordering {
    match (a, b) {
        (ReadOutcome::Missing, ReadOutcome::Missing) => Ordering::Equal,
        (ReadOutcome::Missing, ReadOutcome::Found(_)) => Ordering::Less,
        (ReadOutcome::Found(_), ReadOutcome::Missing) => Ordering::Greater,
        (ReadOutcome::Found(da), ReadOutcome::Found(db)) => da.cmp(db),
    }
}

fn cmp_read_set_entry(a: &ReadSetEntry, b: &ReadSetEntry) -> Ordering {
    cmp_structured_name(&a.const_name, &b.const_name)
        .then(lookup_kind_tag(a.kind).cmp(&lookup_kind_tag(b.kind)))
        .then(cmp_read_outcome(&a.outcome, &b.outcome))
}

fn cmp_digest256(a: &Digest256, b: &Digest256) -> Ordering {
    a.w0.cmp(&b.w0)
        .then(a.w1.cmp(&b.w1))
        .then(a.w2.cmp(&b.w2))
        .then(a.w3.cmp(&b.w3))
}

fn cmp_fired_rule(a: &FiredRule, b: &FiredRule) -> Ordering {
    cmp_structured_name(&a.rule_name, &b.rule_name)
        .then(well_known_tag(&a.well_known).cmp(&well_known_tag(&b.well_known)))
        .then(cmp_digest256(&a.pinned_def_hash, &b.pinned_def_hash))
}

fn sift_down_read_set(xs: &mut Vec<ReadSetEntry>, start: usize, end: usize)
    requires start < end && end <= xs.len()
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    loop
        invariant root < end && end <= xs.len() && xs.len() == old(xs).len()
        decreases end - root
    {
        let Option::Some(two_r) = root.checked_mul(2usize) else {
            break;
        };
        let Option::Some(left) = two_r.checked_add(1usize) else {
            break;
        };
        if left >= end {
            break;
        }
        let mut largest = root;
        if cmp_read_set_entry(&xs[largest], &xs[left]) == Ordering::Less {
            largest = left;
        }
        if let Option::Some(right) = left.checked_add(1usize) {
            if right < end && cmp_read_set_entry(&xs[largest], &xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
    }
}

fn sort_read_set_entries(xs: &mut Vec<ReadSetEntry>)
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut i = n / 2usize;
    while i > 0usize
        invariant i <= n / 2usize && xs.len() == n
        decreases i
    {
        i -= 1usize;
        sift_down_read_set(xs, i, n);
    }
    let mut end = n;
    while end > 1usize
        invariant 1usize <= end && end <= n && xs.len() == n
        decreases end
    {
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_read_set(xs, 0usize, end);
    }
}

fn sift_down_fired_rules(xs: &mut Vec<FiredRule>, start: usize, end: usize)
    requires start < end && end <= xs.len()
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    loop
        invariant root < end && end <= xs.len() && xs.len() == old(xs).len()
        decreases end - root
    {
        let Option::Some(two_r) = root.checked_mul(2usize) else {
            break;
        };
        let Option::Some(left) = two_r.checked_add(1usize) else {
            break;
        };
        if left >= end {
            break;
        }
        let mut largest = root;
        if cmp_fired_rule(&xs[largest], &xs[left]) == Ordering::Less {
            largest = left;
        }
        if let Option::Some(right) = left.checked_add(1usize) {
            if right < end && cmp_fired_rule(&xs[largest], &xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
    }
}

fn sort_fired_rules(xs: &mut Vec<FiredRule>)
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut i = n / 2usize;
    while i > 0usize
        invariant i <= n / 2usize && xs.len() == n
        decreases i
    {
        i -= 1usize;
        sift_down_fired_rules(xs, i, n);
    }
    let mut end = n;
    while end > 1usize
        invariant 1usize <= end && end <= n && xs.len() == n
        decreases end
    {
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_fired_rules(xs, 0usize, end);
    }
}

fn clone_read_set_entry(e: &ReadSetEntry) -> ReadSetEntry with Alloc {
    ReadSetEntry {
        const_name: e.const_name.clone(),
        kind: e.kind.copy(),
        outcome: e.outcome.copy(),
    }
}

fn clone_fired_rule(r: &FiredRule) -> FiredRule with Alloc {
    let wk = well_known_at(well_known_tag(&r.well_known) as usize);
    FiredRule {
        rule_name: r.rule_name.clone(),
        well_known: wk,
        pinned_def_hash: Digest256 {
            w0: r.pinned_def_hash.w0,
            w1: r.pinned_def_hash.w1,
            w2: r.pinned_def_hash.w2,
            w3: r.pinned_def_hash.w3,
        },
    }
}

/// Feeds a hierarchical `StructuredName` into `h` injectively by component tag and payload
/// (never flattened with `.`).
fn hash_structured_name(h: &mut Blake3Hasher, name: &StructuredName) {
    h.update_u64_le(name.components.len() as u64);
    for i in 0usize..name.components.len() {
        match &name.components[i] {
            NameComponent::Str(s) => {
                h.update(&[1u8]);
                h.update_u64_le(s.len() as u64);
                h.update(s.as_bytes());
            }
            NameComponent::Num(n) => {
                h.update(&[2u8]);
                h.update_u64_le(*n);
            }
        }
    }
}

/// Reverse-dependency traversal with optional blocked barrier nodes (for unchanged sealed interfaces).
fn compute_reverse_dependents_with_barriers(
    all_edges: &[(ObjectKey, Vec<ObjectKey>)],
    seeds: &[ObjectKey],
    blocked_a: Option<ObjectKey>,
    blocked_b: Option<ObjectKey>,
) -> (affected: Vec<ObjectKey>) with Alloc + div
    ensures forall i in 0usize..seeds.len() {
        exists j in 0usize..affected.len() { affected[j] == seeds[i] }
    }
{
    let mut dep_to_idx = HashMap::<ObjectKey, usize>::new();
    let mut rev_lists = Vec::<Vec<ObjectKey>>::new();

    for i in 0usize..all_edges.len() {
        let parent = all_edges[i].0.copy();
        let is_blocked_a = match blocked_a {
            Option::Some(b) => b == parent,
            Option::None => false,
        };
        let is_blocked_b = match blocked_b {
            Option::Some(b) => b == parent,
            Option::None => false,
        };
        if is_blocked_a || is_blocked_b {
            continue;
        }
        let deps = &all_edges[i].1;
        for j in 0usize..deps.len() {
            let dep = deps[j].copy();
            match dep_to_idx.get(&dep) {
                Option::Some(idx_ref) => {
                    let idx = *idx_ref;
                    if idx < rev_lists.len() {
                        let p = parent.copy();
                        rev_lists.update(idx, |v| v.push(p));
                    }
                }
                Option::None => {
                    let idx = rev_lists.len();
                    let mut v = Vec::<ObjectKey>::new();
                    v.push(parent.copy());
                    rev_lists.push(v);
                    let _ = dep_to_idx.insert(dep, idx);
                }
            }
        }
    }

    for k in 0usize..rev_lists.len() {
        rev_lists.update(k, |v| sort_object_keys(v));
    }

    let mut seen = HashMap::<ObjectKey, bool>::new();
    let mut affected = Vec::<ObjectKey>::new();
    let mut worklist = Vec::<ObjectKey>::new();

    for i in 0usize..seeds.len()
        invariant forall k: ObjectKey {
            seen.view().contains_key(k) ==> exists j in 0usize..affected.len() { affected[j] == k }
        }
        invariant forall s_i in 0usize..i {
            exists j in 0usize..affected.len() { affected[j] == seeds[s_i] }
        }
    {
        let s = seeds[i].copy();
        if !seen.contains_key(&s) {
            let _ = seen.insert(s.copy(), true);
            affected.push(s.copy());
            worklist.push(s);
        }
    }

    while let Option::Some(cur) = worklist.pop()
        invariant forall i in 0usize..seeds.len() {
            exists j in 0usize..affected.len() { affected[j] == seeds[i] }
        }
    {
        if let Option::Some(idx_ref) = dep_to_idx.get(&cur) {
            let idx = *idx_ref;
            if idx < rev_lists.len() {
                let parents = rev_lists[idx].as_slice();
                for p_i in 0usize..parents.len()
                    invariant forall i in 0usize..seeds.len() {
                        exists j in 0usize..affected.len() { affected[j] == seeds[i] }
                    }
                {
                    let p = parents[p_i].copy();
                    if !seen.contains_key(&p) {
                        let _ = seen.insert(p.copy(), true);
                        affected.push(p.copy());
                        worklist.push(p);
                    }
                }
            }
        }
    }

    affected
}

// ---- Exec closure & impact builders -----------------------------------------------------------------

/// Computes the canonical BLAKE3 closure digest over an already-ordered key slice.
pub fn compute_closure_hash(ordered_keys: &[ObjectKey]) -> (d: Digest)
    ensures d == closure_hash_spec(ordered_keys.view())
{
    let mut h = Blake3Hasher::new();
    h.update(&[TAG_CLOSURE]);
    h.update_u64_le(ordered_keys.len() as u64);
    for i in 0usize..ordered_keys.len() {
        let k = ordered_keys[i];
        h.update(&[k.kind.tag_byte()]);
        h.update(k.digest.as_bytes().as_slice());
    }
    h.finalize()
}

/// Walks the transitive dependency graph starting from `roots` via the active `Store` effect,
/// rejecting missing dependencies, cycles, and closures exceeding `max_nodes`.
///
/// Returns every reachable `ObjectKey` in deterministic topological order (dependencies before
/// dependents) together with its `closure_hash` and per-kind histogram.
pub fn build_closure(
    roots: &[ObjectKey],
    max_nodes: usize,
) -> (r: Result<DepClosure, ClosureError>) with Store + Alloc + div
    requires roots.len() <= max_nodes
    ensures match r {
        Result::Ok(c) => c.topo_order.len() <= max_nodes
            && c.closure_hash == closure_hash_spec(c.topo_order.view()),
        Result::Err(_) => true,
    }
{
    let mut roots_vec = Vec::<ObjectKey>::with_capacity(roots.len());
    roots_vec.extend_from_slice(roots);

    let mut sorted_roots = Vec::<ObjectKey>::with_capacity(roots.len());
    sorted_roots.extend_from_slice(roots);
    sort_object_keys(&mut sorted_roots);

    let mut state = HashMap::<ObjectKey, u8>::new();
    let mut topo_order = Vec::<ObjectKey>::new();
    let mut by_kind_counts: [u64; 12] = splat::<u64, 12>(0u64);
    let mut stack = Vec::<(Option<ObjectKey>, ObjectKey, bool)>::new();
    let mut discovered_count: usize = 0usize;

    for r_idx in 0usize..sorted_roots.len()
        invariant topo_order.len() <= max_nodes
    {
        let root_key = sorted_roots[r_idx].copy();
        if state.contains_key(&root_key) {
            continue;
        }
        stack.push((Option::None, root_key, false));

        while let Option::Some((parent_opt, cur, expanded)) = stack.pop()
            invariant topo_order.len() <= max_nodes
        {
            if expanded {
                match state.get(&cur) {
                    Option::Some(2u8) => {}
                    _ => {
                        if topo_order.len() >= max_nodes {
                            return Result::Err(ClosureError::NodeBudgetExceeded { max_nodes });
                        }
                        let _ = state.insert(cur.copy(), 2u8);
                        let kidx = (cur.kind.tag_byte() - 1u8) as usize;
                        by_kind_counts[kidx] = by_kind_counts[kidx].saturating_add(1u64);
                        topo_order.push(cur);
                    }
                }
                continue;
            }

            match state.get(&cur) {
                Option::Some(1u8) => {
                    return Result::Err(ClosureError::CycleDetected { at: cur });
                }
                Option::Some(2u8) => {
                    continue;
                }
                _ => {}
            }

            let mut deps = match get_deps(cur.copy()) {
                Result::Ok(Option::Some(ds)) => ds,
                Result::Ok(Option::None) => match parent_opt {
                    Option::Some(parent) => {
                        return Result::Err(ClosureError::MissingDependency { parent, missing: cur });
                    }
                    Option::None => {
                        return Result::Err(ClosureError::Store(StoreError::NotFound(cur)));
                    }
                },
                Result::Err(e) => return Result::Err(ClosureError::Store(e)),
            };

            if discovered_count >= max_nodes {
                return Result::Err(ClosureError::NodeBudgetExceeded { max_nodes });
            }
            discovered_count += 1usize;
            let _ = state.insert(cur.copy(), 1u8);
            stack.push((Option::None, cur.copy(), true));

            sort_object_keys(&mut deps);
            let mut d_idx = deps.len();
            while d_idx > 0usize
                invariant d_idx <= deps.len() && topo_order.len() <= max_nodes
                decreases d_idx
            {
                d_idx -= 1usize;
                let dep = deps[d_idx].copy();
                match state.get(&dep) {
                    Option::Some(1u8) => {
                        return Result::Err(ClosureError::CycleDetected { at: dep });
                    }
                    Option::Some(2u8) => {}
                    _ => {
                        stack.push((Option::Some(cur.copy()), dep, false));
                    }
                }
            }
        }
    }

    let closure_hash = compute_closure_hash(topo_order.as_slice());
    Result::Ok(DepClosure {
        roots: roots_vec,
        topo_order,
        closure_hash,
        by_kind_counts,
    })
}

/// Normalizes, deduplicates, and hashes one declaration's read set and fired rules.
pub fn build_read_set_closure(
    subject_key: Digest,
    entries: &[ReadSetEntry],
    fired_rules: &[FiredRule],
) -> (c: ReadSetClosure) with Alloc + div
    ensures c.subject_key == subject_key
{
    let mut sorted_entries = Vec::<ReadSetEntry>::with_capacity(entries.len());
    for i in 0usize..entries.len() {
        sorted_entries.push(clone_read_set_entry(&entries[i]));
    }
    sort_read_set_entries(&mut sorted_entries);

    let mut norm_entries = Vec::<ReadSetEntry>::with_capacity(sorted_entries.len());
    for entry in sorted_entries {
        let is_dup = match norm_entries.last() {
            Option::Some(prev) => cmp_read_set_entry(prev, &entry) == Ordering::Equal,
            Option::None => false,
        };
        if !is_dup {
            norm_entries.push(entry);
        }
    }

    let mut sorted_rules = Vec::<FiredRule>::with_capacity(fired_rules.len());
    for i in 0usize..fired_rules.len() {
        sorted_rules.push(clone_fired_rule(&fired_rules[i]));
    }
    sort_fired_rules(&mut sorted_rules);

    let mut norm_rules = Vec::<FiredRule>::with_capacity(sorted_rules.len());
    for rule in sorted_rules {
        let is_dup = match norm_rules.last() {
            Option::Some(prev) => cmp_fired_rule(prev, &rule) == Ordering::Equal,
            Option::None => false,
        };
        if !is_dup {
            norm_rules.push(rule);
        }
    }

    let mut h = Blake3Hasher::new();
    h.update(&[TAG_READSET]);
    h.update(subject_key.as_bytes().as_slice());
    h.update_u64_le(norm_entries.len() as u64);
    for i in 0usize..norm_entries.len() {
        let e = &norm_entries[i];
        hash_structured_name(&mut h, &e.const_name);
        h.update(&[lookup_kind_tag(e.kind)]);
        match &e.outcome {
            ReadOutcome::Missing => h.update(&[0u8]),
            ReadOutcome::Found(d) => {
                h.update(&[1u8]);
                h.update(d.as_bytes().as_slice());
            }
        }
    }
    h.update_u64_le(norm_rules.len() as u64);
    for j in 0usize..norm_rules.len() {
        let r = &norm_rules[j];
        hash_structured_name(&mut h, &r.rule_name);
        h.update(&[well_known_tag(&r.well_known)]);
        h.update_u64_le(r.pinned_def_hash.w0);
        h.update_u64_le(r.pinned_def_hash.w1);
        h.update_u64_le(r.pinned_def_hash.w2);
        h.update_u64_le(r.pinned_def_hash.w3);
    }
    let read_set_hash = h.finalize();

    ReadSetClosure {
        subject_key,
        entries: norm_entries,
        fired_rules: norm_rules,
        read_set_hash,
    }
}

/// Aggregates and normalizes the read-set entries and fired rules across every `DeclReceipt` in a
/// checked unit.
pub fn collect_unit_read_set(
    unit_key: Digest,
    decls: &[DeclReceipt],
) -> (c: ReadSetClosure) with Alloc + div
    ensures c.subject_key == unit_key
{
    let mut all_entries = Vec::<ReadSetEntry>::new();
    let mut all_rules = Vec::<FiredRule>::new();
    for i in 0usize..decls.len() {
        let d = &decls[i];
        for e_i in 0usize..d.read_set.len() {
            all_entries.push(clone_read_set_entry(&d.read_set[e_i]));
        }
        for r_i in 0usize..d.fired_rules.len() {
            all_rules.push(clone_fired_rule(&d.fired_rules[r_i]));
        }
    }
    build_read_set_closure(unit_key, all_entries.as_slice(), all_rules.as_slice())
}

/// Computes the deduplicated transitive reverse-dependency set of `seeds` over explicit edge list
/// `all_edges: &[(parent_key, direct_deps)]`.
pub fn compute_reverse_dependents(
    all_edges: &[(ObjectKey, Vec<ObjectKey>)],
    seeds: &[ObjectKey],
) -> (affected: Vec<ObjectKey>) with Alloc + div
    ensures forall i in 0usize..seeds.len() {
        exists j in 0usize..affected.len() { affected[j] == seeds[i] }
    }
{
    compute_reverse_dependents_with_barriers(all_edges, seeds, Option::None, Option::None)
}

/// Evaluates the exact invalidation impact of editing a closed function's `Core0Scc`.
///
/// When both `old_model_iface == new_model_iface` and `old_mach_iface == new_mach_iface`, callers
/// that did not inline the function are excluded from `affected_keys` and `rekeyed_certs`: only
/// the function's own obligations, `f::body` body-dependent law units, its own certificates, and
/// callers whose `inst` certificate explicitly recorded an inlined dependency are re-keyed.
pub fn closed_body_edit_impact(
    changed_scc: ObjectKey,
    old_model_iface: Digest,
    new_model_iface: Digest,
    old_mach_iface: Digest,
    new_mach_iface: Digest,
    all_edges: &[(ObjectKey, Vec<ObjectKey>)],
) -> (impact: EditImpact) with Alloc + div
    requires changed_scc.kind == ObjectKind::CoreScc
    ensures impact.changed_scc == changed_scc
    ensures impact.model_iface_changed == (old_model_iface != new_model_iface)
    ensures impact.machine_iface_changed == (old_mach_iface != new_mach_iface)
{
    let model_iface_changed = !old_model_iface.eq(&new_model_iface);
    let machine_iface_changed = !old_mach_iface.eq(&new_mach_iface);

    let old_model_key = ObjectKey {
        kind: ObjectKind::Interface,
        digest: old_model_iface.copy(),
    };
    let old_mach_key = ObjectKey {
        kind: ObjectKind::Interface,
        digest: old_mach_iface.copy(),
    };

    let mut seeds = Vec::<ObjectKey>::with_capacity(3usize);
    seeds.push(changed_scc.copy());
    if model_iface_changed {
        seeds.push(old_model_key.copy());
    }
    if machine_iface_changed {
        seeds.push(old_mach_key.copy());
    }

    let blocked_model = if model_iface_changed {
        Option::None
    } else {
        Option::Some(old_model_key.copy())
    };
    let blocked_mach = if machine_iface_changed {
        Option::None
    } else {
        Option::Some(old_mach_key.copy())
    };

    let affected_keys = compute_reverse_dependents_with_barriers(
        all_edges,
        seeds.as_slice(),
        blocked_model,
        blocked_mach,
    );

    let mut rekeyed_certs = Vec::<ObjectKey>::new();
    for i in 0usize..affected_keys.len() {
        let k = affected_keys[i].copy();
        if k.kind == ObjectKind::Certificate {
            rekeyed_certs.push(k);
        }
    }

    let body_seed: [ObjectKey; 1] = [changed_scc.copy()];
    let body_affected = compute_reverse_dependents_with_barriers(
        all_edges,
        body_seed.as_slice(),
        Option::Some(old_model_key),
        Option::Some(old_mach_key),
    );
    let mut rekeyed_body_laws = Vec::<ObjectKey>::new();
    for i in 0usize..body_affected.len() {
        let k = body_affected[i].copy();
        if k.kind == ObjectKind::Declaration {
            rekeyed_body_laws.push(k);
        }
    }

    EditImpact {
        changed_scc,
        model_iface_changed,
        machine_iface_changed,
        affected_keys,
        rekeyed_certs,
        rekeyed_body_laws,
    }
}

// ---- Soundness & monotonicity laws ------------------------------------------------------------------

/// Zero-step reachability is exactly the root set `roots`.
#[simp]
pub law reachable_zero_is_roots(graph: DepGraph, roots: Set<ObjectKey>, nodes: Seq<ObjectKey>)
    ensures reachable_in_steps(graph, roots, nodes, 0) == roots
    by simp([reachable_in_steps]);

/// `expand_one_step` never drops any key already present in `current`.
pub law expand_one_step_superset(graph: DepGraph, current: Set<ObjectKey>, nodes: Seq<ObjectKey>)
    ensures current.subset(expand_one_step(graph, current, nodes))
    decreases nodes.len()
{
    by then(induction(nodes), crush([expand_one_step, Set::subset_iff, Set::contains_union]))
}

/// Every key in `roots` remains reachable after any number of expansion steps `steps`.
pub law roots_subset_reachable(
    graph: DepGraph,
    roots: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
    steps: Nat,
)
    ensures roots.subset(reachable_in_steps(graph, roots, nodes, steps))
    decreases steps
{
    by then(
        induction(steps),
        crush([reachable_in_steps, expand_one_step_superset, Set::subset_refl, Set::subset_trans]),
    )
}

/// `expand_one_step` is monotone in its current frontier set.
pub law expand_one_step_mono(
    graph: DepGraph,
    a: Set<ObjectKey>,
    b: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
)
    requires a.subset(b)
    ensures expand_one_step(graph, a, nodes).subset(expand_one_step(graph, b, nodes))
    decreases nodes.len()
{
    by then(induction(nodes), crush([expand_one_step, Set::subset_iff, Set::contains_union]))
}

/// Expanding `roots_a ⊆ roots_b` for the same number of steps preserves subset inclusion.
pub law reachable_monotonic_roots(
    graph: DepGraph,
    roots_a: Set<ObjectKey>,
    roots_b: Set<ObjectKey>,
    nodes: Seq<ObjectKey>,
    steps: Nat,
)
    requires roots_a.subset(roots_b)
    ensures reachable_in_steps(graph, roots_a, nodes, steps)
        .subset(reachable_in_steps(graph, roots_b, nodes, steps))
    decreases steps
{
    by then(induction(steps), crush([reachable_in_steps, expand_one_step_mono]))
}

/// Closure hashing is deterministic over ordered `ObjectKey` sequences.
pub law closure_hash_deterministic(a: Seq<ObjectKey>, b: Seq<ObjectKey>)
    requires a == b
    ensures closure_hash_spec(a) == closure_hash_spec(b)
    by crush([closure_hash_spec]);

/// Preserving both sealed interfaces leaves both `model_iface_changed` and `machine_iface_changed` false.
#[simp]
pub law preserved_interfaces_unchanged(m: Digest, mach: Digest)
    ensures sealed_interfaces_preserved(m, m, mach, mach)
    by crush([sealed_interfaces_preserved]);
