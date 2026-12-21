//! Persistent salsa-like build-graph query server shared by the CLI and LSP (`tools/server/graph.tl`).:
//!
//! - Wraps `compiler::driver::queries::BuildGraph` inside a persistent, revision-stamped
//!   `ServerGraph` serving demand-driven queries from `.tl` source items through obligations,
//!   laws, per-function certificates, objects, and linked images.
//! - Tracks every build target (`TargetId`) with its `TargetKind` (`Item`, `Obligation`, `Law`,
//!   `Certificate`, `ObjectFile`, `LinkedImage`), explicit dependency edges, recorded deterministic
//!   step cost (`cost_steps`), whether a theorem covers it (`has_theorem`: — a target with
//!   no theorem is ALWAYS red), and its exact checker-attributed status (`LeafCheckerStatus`,
//!   never a bare `"verified"`).
//! - Applies salsa-style early cutoff (`verified_at` / `changed_at`) together with the
//!   model/machine dual-interface split (`classify_edit_invalidation`): editing a closed body that
//!   preserves both `model_iface` and `machine_iface` re-keys zero other functions' models or
//!   non-inlining certificates.
//! - Maintains per-machine steps-to-microseconds calibration (`StepCalibration`)
//!   so deterministic `Steps` budgets remain advisory-readable as wall time without ever gating on
//!   wall clock.

use compiler::driver::leaves::LeafCheckerStatus;
use compiler::driver::queries::{
    BuildGraph, DriverItemId, DualIfaceHashes, EditImpact, MemoEntry, QueryErr, QueryKey,
    QueryKind, QueryRev, QueryStats, classify_edit_invalidation, impact_invalidates_caller_certs,
    impact_invalidates_caller_models,
};
use door::types::{Digest, FunId, ObLabel};
use kernel::receipts::GateKind;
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
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::hash::{Hash, Hasher};
use std::tools::blake3::hash as blake3_hash;
use std::tools::store::{ObjectKey, ObjectKind, Store};
use tactics_api::attrs::simp;

// ---- Build Target Identity & Classification ---------------------------------------------------------

/// Stable 64-bit build-graph target handle scheduled by `tools::server::sched` and evaluated by
/// `tools::server::gates`.
pub struct TargetId(pub u64);

impl TargetId {
    /// Constructs a `TargetId` from raw 64-bit identifier `raw`.
    pub open(pub) fn from_raw(raw: u64) -> (id: TargetId)
        ensures id.0 == raw
    {
        TargetId(raw)
    }

    /// Extracts the underlying 64-bit target identifier.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }
}

impl Copy for TargetId {
    open(pub) fn copy(&self) -> (r: TargetId)
        ensures r == *self
    {
        TargetId(self.0)
    }
}

impl Clone for TargetId {
    open(pub) fn clone(&self) -> (c: TargetId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TargetId {
    open(pub) fn eq(&self, other: &TargetId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([TargetId::eq]);
}

impl Ord for TargetId {
    open(pub) fn cmp(&self, other: &TargetId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([TargetId::cmp]);
    law cmp_antisym(a, b) by crush([TargetId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([TargetId::cmp]);
}

impl Hash for TargetId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u64(self.0)
    }
}

/// Kind of schedulable unit tracked in `ServerGraph`.
pub enum TargetKind {
    /// Source item / front-end + Core₀ elaboration unit.
    Item,
    /// Single function safety or postcondition obligation (`f::Obs`).
    Obligation,
    /// Top-level or trait `law` target (must produce a kernel-checked theorem).
    Law,
    /// Per-function compiler refinement/layout certificate (`CertKey`, 4 checks/fn).
    Certificate,
    /// Compiled ELF or Mach-O object file (`ObjectKind::ObjectFile`).
    ObjectFile,
    /// Linked executable or library image with whole-program `ProgCert` (`ObjectKind::Image`).
    LinkedImage,
}

impl TargetKind {
    /// Canonical single-byte discriminant (`0..=5`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 5u8
    {
        match self {
            TargetKind::Item => 0u8,
            TargetKind::Obligation => 1u8,
            TargetKind::Law => 2u8,
            TargetKind::Certificate => 3u8,
            TargetKind::ObjectFile => 4u8,
            TargetKind::LinkedImage => 5u8,
        }
    }

    /// Whether a target of this kind MUST carry a kernel-checked theorem to be green.
    pub open(pub) fn requires_theorem(self) -> (req: bool)
        ensures req <==> (self == TargetKind::Obligation
            || self == TargetKind::Law
            || self == TargetKind::Certificate
            || self == TargetKind::LinkedImage)
    {
        match self {
            TargetKind::Obligation
            | TargetKind::Law
            | TargetKind::Certificate
            | TargetKind::LinkedImage => true,
            TargetKind::Item | TargetKind::ObjectFile => false,
        }
    }
}

impl Copy for TargetKind {
    open(pub) fn copy(&self) -> (r: TargetKind)
        ensures r == *self
    {
        match self {
            TargetKind::Item => TargetKind::Item,
            TargetKind::Obligation => TargetKind::Obligation,
            TargetKind::Law => TargetKind::Law,
            TargetKind::Certificate => TargetKind::Certificate,
            TargetKind::ObjectFile => TargetKind::ObjectFile,
            TargetKind::LinkedImage => TargetKind::LinkedImage,
        }
    }
}

impl Clone for TargetKind {
    open(pub) fn clone(&self) -> (c: TargetKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TargetKind {
    open(pub) fn eq(&self, other: &TargetKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([TargetKind::eq, TargetKind::tag]);
}

// ---- Build Unit Node, Machine Calibration & Source Edits --------------------------------------------

/// Per-machine advisory calibration converting deterministic `Steps` to estimated microseconds
/// (budgets gate strictly on `Steps`, never wall clock).
pub struct StepCalibration {
    /// Measured deterministic steps per millisecond on this host (`> 0`).
    steps_per_ms: u64,
    /// Number of calibration samples averaged into `steps_per_ms`.
    sample_count: u64,
} invariant {
    self.steps_per_ms > 0u64
}

impl Copy for StepCalibration {
    open fn copy(&self) -> (r: StepCalibration)
        ensures r == *self
    {
        StepCalibration {
            steps_per_ms: self.steps_per_ms,
            sample_count: self.sample_count,
        }
    }
}

impl Clone for StepCalibration {
    open fn clone(&self) -> (c: StepCalibration)
        ensures c == *self
    {
        self.copy()
    }
}

impl StepCalibration {
    /// Constructs a `StepCalibration` from positive `steps_per_ms` and `sample_count`.
    pub fn new(steps_per_ms: u64, sample_count: u64) -> (c: StepCalibration)
        requires steps_per_ms > 0u64
        ensures c.steps_per_ms() == steps_per_ms && c.sample_count() == sample_count
    {
        StepCalibration { steps_per_ms, sample_count }
    }

    /// Measured deterministic steps per millisecond on this host (strictly positive).
    pub fn steps_per_ms(&self) -> (s: u64)
        ensures s > 0u64
    {
        self.steps_per_ms
    }

    /// Number of calibration samples averaged into `steps_per_ms`.
    pub fn sample_count(&self) -> (n: u64)
        ensures true
    {
        self.sample_count
    }

    /// Default initial calibration (`10_000` steps/ms before host benchmark samples arrive).
    pub fn default_initial() -> (c: StepCalibration)
        ensures c.steps_per_ms() == 10_000u64 && c.sample_count() == 0u64
    {
        StepCalibration {
            steps_per_ms: 10_000u64,
            sample_count: 0u64,
        }
    }

    /// Converts deterministic `steps` into an advisory wall-time estimate in milliseconds.
    pub fn estimate_ms(&self, steps: u64) -> (ms: u64)
        ensures (steps == 0u64) ==> (ms == 0u64)
    {
        if steps == 0u64 {
            0u64
        } else {
            let q = steps / self.steps_per_ms;
            if q == 0u64 { 1u64 } else { q }
        }
    }
}

/// One persistent build-graph node representing an item, obligation, law, certificate, object,
/// or linked image.
pub struct BuildUnitNode {
    /// Stable target identifier within `ServerGraph`.
    pub id: TargetId,
    /// Target kind (`Item`, `Obligation`, `Law`, `Certificate`, `ObjectFile`, `LinkedImage`).
    pub kind: TargetKind,
    /// Underlying memoization query key in `compiler::driver::queries::BuildGraph`.
    pub query_key: QueryKey,
    /// Stable `DriverItemId` linking back to HIR/Core₀ item views.
    pub item_id: DriverItemId,
    /// Optional 64-bit symbol digest (`FunId`) when this target belongs to a function.
    pub fun_id: Option<FunId>,
    /// Optional positional-ordinal-free obligation label (`<scope>.<kind>[(<anchor>)]`).
    pub ob_label: Option<ObLabel>,
    /// Direct upstream `TargetId` dependencies that must complete before this unit runs.
    pub deps: Vec<TargetId>,
    /// Dependency locality group digest used to pack ~1 s checker batches.
    pub locality_group: Digest,
    /// Last recorded deterministic step cost (used by `sched.tl` for work-stealing weights).
    pub recorded_cost_steps: u64,
    /// Whether a real kernel-checkable theorem statement exists for this target (:
    /// a theorem-requiring target with `!has_theorem` is ALWAYS flagged red).
    pub has_theorem: bool,
    /// Exact checker-attributed verification status (never bare `"verified"`).
    pub status: LeafCheckerStatus,
    /// Latest content-addressed store object key produced for this target, if any.
    pub artifact_key: Option<ObjectKey>,
    /// Latest checker receipt object key (`ObjectKind::Receipt`) vouching for this target, if any.
    pub receipt_key: Option<ObjectKey>,
    /// Revision at which this node was last verified fresh via early cutoff.
    pub verified_at: QueryRev,
    /// Revision at which this node's output artifact last changed.
    pub changed_at: QueryRev,
}

impl Drop for BuildUnitNode {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BuildUnitNode {
            id: _,
            kind: _,
            query_key: _,
            item_id: _,
            fun_id: _,
            ob_label,
            deps,
            locality_group: _,
            recorded_cost_steps: _,
            has_theorem: _,
            status: _,
            artifact_key: _,
            receipt_key: _,
            verified_at: _,
            changed_at: _,
        } = self;
        let _ = (ob_label, deps);
    }
}

/// One edited `.tl` source unit pushed to the persistent build server by CLI or LSP.
pub struct SourceEdit {
    /// Workspace-relative canonical `.tl` file path.
    pub unit_path: String,
    /// Updated full UTF-8 source bytes.
    pub new_bytes: Vec<u8>,
}

impl Drop for SourceEdit {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SourceEdit { unit_path, new_bytes } = self;
        let _ = (unit_path, new_bytes);
    }
}

/// Summary returned after applying one batch of `SourceEdit`s to `ServerGraph`.
pub struct EditApplyReport {
    /// New monotonic build-graph revision after applying the edits.
    pub new_rev: QueryRev,
    /// Number of source files whose content digest actually changed.
    pub changed_files: usize,
    /// Directly and transitively invalidated `TargetId`s in the changed closure.
    pub invalidated_targets: Vec<TargetId>,
    /// Functions whose closed bodies changed while preserving both model and machine interfaces.
    pub closed_body_isolated_funs: usize,
    /// Functions whose machine interface changed without invalidating caller models.
    pub machine_only_changed_funs: usize,
}

impl Drop for EditApplyReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EditApplyReport {
            new_rev: _,
            changed_files: _,
            invalidated_targets,
            closed_body_isolated_funs: _,
            machine_only_changed_funs: _,
        } = self;
        let _ = invalidated_targets;
    }
}

/// Immutable lightweight snapshot exposed to LSP infoview, CLI `tlc --leaves`, and `tools/query`.
pub struct GraphSnapshot {
    /// Revision captured by this snapshot.
    pub rev: QueryRev,
    /// Workspace root manifest digest.
    pub workspace_digest: Digest,
    /// Total registered targets in the graph.
    pub total_targets: usize,
    /// Count of targets currently flagged red for lacking a theorem.
    pub missing_theorem_targets: usize,
    /// Cumulative query hit/miss statistics at `rev`.
    pub query_stats: QueryStats,
}

impl Copy for GraphSnapshot {
    open(pub) fn copy(&self) -> (r: GraphSnapshot)
        ensures r == *self
    {
        GraphSnapshot {
            rev: self.rev,
            workspace_digest: self.workspace_digest.copy(),
            total_targets: self.total_targets,
            missing_theorem_targets: self.missing_theorem_targets,
            query_stats: self.query_stats.copy(),
        }
    }
}

impl Clone for GraphSnapshot {
    open(pub) fn clone(&self) -> (c: GraphSnapshot)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Greenness & Dual-Interface Isolation Predicates ------------------------------------------

/// Normative target greenness predicate for `gate`:
/// a target that requires a theorem and has `!node.has_theorem` is NEVER green!
pub open(pub) fn target_is_green_for_gate(node: &BuildUnitNode, gate: GateKind) -> (green: bool)
    ensures (node.kind.requires_theorem() && !node.has_theorem) ==> !green
    ensures green ==> (!node.kind.requires_theorem() || node.status.satisfies_gate(gate))
{
    if node.kind.requires_theorem() {
        node.has_theorem && node.status.satisfies_gate(gate)
    } else {
        node.artifact_key.is_some()
    }
}

/// Ghost predicate asserting every registered target in `nodes` that requires a theorem has
/// `has_theorem == true` and satisfies `gate`.
pub open(pub) ghost fn all_targets_green_spec(nodes: Seq<BuildUnitNode>, gate: GateKind) -> Prop {
    forall i: Nat {
        i < nodes.len() ==> target_is_green_for_gate(&nodes.index_at(i), gate)
    }
}

// ---- Persistent `ServerGraph` -----------------------------------------------------------------------

/// Persistent salsa-like build graph owned by the Tactile build server.
pub struct ServerGraph {
    /// Wrapped compiler-driver incremental memoization graph (`compiler/driver/queries.tl`).
    driver: BuildGraph,
    /// Registered build targets indexed by `TargetId`.
    nodes: HashMap<TargetId, BuildUnitNode>,
    /// Secondary lookup from canonical `QueryKey` to `TargetId`.
    by_query: HashMap<QueryKey, TargetId>,
    /// Deterministic creation-order list of all registered `TargetId`s.
    ordered_ids: Vec<TargetId>,
    /// Next fresh monotonic `TargetId` counter.
    next_target_id: u64,
    /// Worktree identifier used for GC root binding (`"worktree:<worktree_id>"`).
    worktree_id: String,
    /// Per-machine advisory steps-to-ms calibration.
    calibration: StepCalibration,
}

impl Drop for ServerGraph {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ServerGraph {
            driver,
            nodes,
            by_query,
            ordered_ids,
            next_target_id: _,
            worktree_id,
            calibration: _,
        } = self;
        let _ = (driver, nodes, by_query, ordered_ids, worktree_id);
    }
}

impl ServerGraph {
    /// Creates a new empty `ServerGraph` for `worktree_id` rooted at `workspace_digest`.
    pub fn new(workspace_digest: Digest, worktree_id: &str) -> (g: ServerGraph) with Alloc
        ensures g.current_rev() == QueryRev::ZERO
            && g.target_count() == 0usize
    {
        ServerGraph {
            driver: BuildGraph::new(workspace_digest),
            nodes: HashMap::new(),
            by_query: HashMap::new(),
            ordered_ids: Vec::new(),
            next_target_id: 1u64,
            worktree_id: String::from_str(worktree_id),
            calibration: StepCalibration::default_initial(),
        }
    }

    /// Returns the current monotonic salsa revision counter.
    pub fn current_rev(&self) -> (r: QueryRev)
        ensures r == self.driver_graph().current_rev
    {
        self.driver.current_rev
    }

    /// Returns the number of registered `BuildUnitNode` targets in `self`.
    pub fn target_count(&self) -> (n: usize)
        ensures true
    {
        self.ordered_ids.len()
    }

    /// Borrows the underlying `compiler::driver::queries::BuildGraph`.
    pub fn driver_graph(&self) -> (d: &BuildGraph)
        ensures true
    {
        &self.driver
    }

    /// Borrows the worktree identifier associated with this server graph.
    pub fn worktree_id(&self) -> (w: &str)
        ensures true
    {
        self.worktree_id.as_str()
    }

    /// Returns a copy of the active steps-to-ms calibration.
    pub fn calibration(&self) -> (c: StepCalibration)
        ensures true
    {
        self.calibration.copy()
    }

    /// Returns the next fresh monotonic `TargetId` counter value.
    pub fn next_target_id(&self) -> (id: u64)
        ensures id >= 1u64
    {
        self.next_target_id
    }

    /// Registers a new target node in `self` (or updates an existing node with the same
    /// `QueryKey`), returning its stable `TargetId`.
    pub fn upsert_target(
        &mut self,
        kind: TargetKind,
        query_key: QueryKey,
        item_id: DriverItemId,
        fun_id: Option<FunId>,
        ob_label: Option<ObLabel>,
        deps: Vec<TargetId>,
        locality_group: Digest,
        has_theorem: bool,
    ) -> (id: TargetId) with Alloc
        requires self.next_target_id() < u64::MAX
        ensures id.raw() > 0u64
    {
        if let Option::Some(existing_ref) = self.by_query.get(&query_key) {
            let existing = *existing_ref;
            if existing.raw() > 0u64 {
                let _ = self.nodes.update(&existing, |node: &mut BuildUnitNode| -> () with Alloc {
                    node.kind = kind;
                    node.item_id = item_id;
                    node.fun_id = fun_id;
                    node.ob_label = ob_label;
                    node.deps = deps;
                    node.locality_group = locality_group;
                    node.has_theorem = has_theorem;
                });
                return existing;
            }
        }
        let raw_id = if self.next_target_id == 0u64 { 1u64 } else { self.next_target_id };
        let id = TargetId::from_raw(raw_id);
        self.next_target_id = raw_id + 1u64;
        let node = BuildUnitNode {
            id,
            kind,
            query_key: query_key.copy(),
            item_id,
            fun_id,
            ob_label,
            deps,
            locality_group,
            recorded_cost_steps: 0u64,
            has_theorem,
            status: LeafCheckerStatus::Open,
            artifact_key: Option::None,
            receipt_key: Option::None,
            verified_at: QueryRev::ZERO,
            changed_at: self.driver.current_rev,
        };
        let _ = self.nodes.insert(id, node);
        let _ = self.by_query.insert(query_key, id);
        self.ordered_ids.push(id);
        id
    }

    /// Looks up a registered `BuildUnitNode` by `TargetId`.
    pub fn get_target(&self, id: TargetId) -> (n: Option<&BuildUnitNode>)
        ensures true
    {
        self.nodes.get(&id)
    }

    /// Applies a batch of edited `.tl` files, bumping the revision counter, classifying per-function
    /// dual-interface transitions via `classify_edit_invalidation`, and computing the minimal
    /// invalidated target closure.
    pub fn apply_source_edits(
        &mut self,
        edits: &[SourceEdit],
    ) -> (r: Result<EditApplyReport, QueryErr>) with Store + Trace + Steps + Alloc + div
        requires self.current_rev().raw() < u64::MAX
        ensures match r {
            Result::Ok(rep) => rep.new_rev.raw() >= old(self).current_rev().raw(),
            Result::Err(_) => true,
        }
    {
        Steps::tick(1u64);
        if edits.is_empty() {
            return Result::Ok(EditApplyReport {
                new_rev: self.driver.current_rev,
                changed_files: 0usize,
                invalidated_targets: Vec::new(),
                closed_body_isolated_funs: 0usize,
                machine_only_changed_funs: 0usize,
            });
        }

        let mut changed_sources = Vec::<(QueryKey, ObjectKey)>::new();
        let empty_deps: Vec<ObjectKey> = Vec::new();
        for i in 0usize..edits.len() {
            Steps::tick(1u64);
            let path_digest = blake3_hash(edits[i].unit_path.as_bytes());
            let qkey = QueryKey {
                kind: QueryKind::SourceUnit,
                subject: path_digest,
                variant_salt: 0u64,
            };
            let new_key = match Store::put(
                ObjectKind::SourceUnit,
                empty_deps.as_slice(),
                edits[i].new_bytes.as_slice(),
            ) {
                Result::Ok(k) => k,
                Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
            };
            let unchanged = match self.driver.memos.get(&qkey) {
                Option::Some(prev) => prev.artifact_key.eq(&new_key),
                Option::None => false,
            };
            if !unchanged {
                changed_sources.push((qkey, new_key));
            }
        }

        let changed_files = changed_sources.len();
        if changed_files == 0usize {
            return Result::Ok(EditApplyReport {
                new_rev: self.driver.current_rev,
                changed_files: 0usize,
                invalidated_targets: Vec::new(),
                closed_body_isolated_funs: 0usize,
                machine_only_changed_funs: 0usize,
            });
        }

        let new_rev = self.driver.bump_revision();
        let mut changed_qkey_set = HashMap::<QueryKey, bool>::with_capacity(changed_files);
        for i in 0usize..changed_sources.len() {
            let qk = changed_sources[i].0.copy();
            let ak = changed_sources[i].1.copy();
            let _ = changed_qkey_set.insert(qk.copy(), true);
            let entry = MemoEntry {
                key: qk.copy(),
                deps: Vec::new(),
                verified_at: new_rev,
                changed_at: new_rev,
                artifact_key: ak,
                cost_steps: 1u64,
            };
            let _ = self.driver.memos.insert(qk, entry);
        }

        // Build reverse dependency map across registered targets.
        let mut rev_deps = HashMap::<TargetId, Vec<TargetId>>::new();
        for i in 0usize..self.ordered_ids.len() {
            let tid = self.ordered_ids[i];
            if let Option::Some(node) = self.nodes.get(&tid) {
                for d in 0usize..node.deps.len() {
                    let dep = node.deps[d];
                    let updated = rev_deps.update(&dep, |v: &mut Vec<TargetId>| -> () with Alloc {
                        v.push(tid);
                    });
                    if updated.is_none() {
                        let mut v = Vec::<TargetId>::new();
                        v.push(tid);
                        let _ = rev_deps.insert(dep, v);
                    }
                }
            }
        }

        // Seed directly affected targets from changed source query keys.
        let mut invalidated_set = HashMap::<TargetId, bool>::new();
        let mut invalidated_targets = Vec::<TargetId>::new();
        let mut worklist = Vec::<TargetId>::new();
        for i in 0usize..self.ordered_ids.len() {
            let tid = self.ordered_ids[i];
            if let Option::Some(node) = self.nodes.get(&tid) {
                if changed_qkey_set.contains_key(&node.query_key) {
                    if !invalidated_set.contains_key(&tid) {
                        let _ = invalidated_set.insert(tid, true);
                        invalidated_targets.push(tid);
                        worklist.push(tid);
                    }
                }
            }
        }

        // Propagate invalidation respecting the model/machine dual-interface split.
        let mut closed_body_isolated_funs: usize = 0usize;
        let mut machine_only_changed_funs: usize = 0usize;
        let mut head: usize = 0usize;
        while head < worklist.len() {
            let cur = worklist[head];
            head += 1usize;

            let (cur_fun, cur_impact) = match self.nodes.get(&cur) {
                Option::Some(node) => {
                    let imp = match node.fun_id {
                        Option::Some(fid) => match self.driver.dual_ifaces.get(&fid) {
                            Option::Some(ifaces) => {
                                let updated_ifaces = DualIfaceHashes {
                                    fun_id: ifaces.fun_id,
                                    item_id: ifaces.item_id,
                                    model_iface: ifaces.model_iface.copy(),
                                    machine_iface: ifaces.machine_iface.copy(),
                                    impl_hash: node.locality_group.copy(),
                                    open_scope: ifaces.open_scope,
                                };
                                classify_edit_invalidation(ifaces, &updated_ifaces)
                            }
                            Option::None => EditImpact::ModelIfaceChanged,
                        },
                        Option::None => EditImpact::ModelIfaceChanged,
                    };
                    (node.fun_id, imp)
                }
                Option::None => (Option::None, EditImpact::NoChange),
            };

            if cur_impact == EditImpact::ClosedBodyOnly {
                closed_body_isolated_funs += 1usize;
            } else if cur_impact == EditImpact::MachineIfaceOnly {
                machine_only_changed_funs += 1usize;
            }

            let inv_models = impact_invalidates_caller_models(cur_impact);
            let inv_certs = impact_invalidates_caller_certs(cur_impact);
            if let Option::Some(dependents) = rev_deps.get(&cur) {
                for k in 0usize..dependents.len() {
                    let dep_tid = dependents[k];
                    if invalidated_set.contains_key(&dep_tid) {
                        continue;
                    }
                    let should_invalidate = match self.nodes.get(&dep_tid) {
                        Option::Some(dn) => {
                            let same_fun = match (cur_fun, dn.fun_id) {
                                (Option::Some(a), Option::Some(b)) => a == b,
                                _ => false,
                            };
                            if same_fun {
                                true
                            } else {
                                match dn.kind {
                                    TargetKind::Item | TargetKind::Obligation | TargetKind::Law => inv_models,
                                    TargetKind::Certificate
                                    | TargetKind::ObjectFile
                                    | TargetKind::LinkedImage => inv_certs,
                                }
                            }
                        }
                        Option::None => false,
                    };
                    if should_invalidate {
                        let _ = invalidated_set.insert(dep_tid, true);
                        invalidated_targets.push(dep_tid);
                        worklist.push(dep_tid);
                    }
                }
            }
        }

        // Stamp invalidated targets with `new_rev` and reset verification status to `Open`.
        for i in 0usize..invalidated_targets.len() {
            let tid = invalidated_targets[i];
            let _ = self.nodes.update(&tid, |node: &mut BuildUnitNode| {
                node.changed_at = new_rev;
                node.status = LeafCheckerStatus::Open;
            });
        }

        Trace::label("graph:apply_source_edits");
        Result::Ok(EditApplyReport {
            new_rev,
            changed_files,
            invalidated_targets,
            closed_body_isolated_funs,
            machine_only_changed_funs,
        })
    }

    fn demand_target_guarded(
        &mut self,
        id: TargetId,
        visiting: &mut Vec<TargetId>,
    ) -> (r: Result<ObjectKey, QueryErr>) with Store + Trace + Steps + Alloc + div {
        Steps::tick(1u64);
        let (qkey, verified_at, artifact_opt, deps_copy) = match self.nodes.get(&id) {
            Option::Some(node) => {
                if node.verified_at == self.driver.current_rev {
                    if let Option::Some(ak) = node.artifact_key {
                        self.driver.stats.memo_hits = self.driver.stats.memo_hits.saturating_add(1u64);
                        return Result::Ok(ak);
                    }
                }
                let mut dc = Vec::<TargetId>::with_capacity(node.deps.len());
                for i in 0usize..node.deps.len() {
                    dc.push(node.deps[i]);
                }
                (node.query_key.copy(), node.verified_at, node.artifact_key, dc)
            }
            Option::None => {
                return Result::Err(QueryErr::NotFound(String::from_str("unknown target id")));
            }
        };

        for vi in 0usize..visiting.len() {
            if visiting[vi] == id {
                return Result::Err(QueryErr::CycleDetected(qkey));
            }
        }
        visiting.push(id);

        let mut deps_clean = true;
        for i in 0usize..deps_copy.len() {
            let dep_id = deps_copy[i];
            let _ = match self.demand_target_guarded(dep_id, visiting) {
                Result::Ok(k) => k,
                Result::Err(e) => {
                    let _ = visiting.pop();
                    return Result::Err(e);
                }
            };
            match self.nodes.get(&dep_id) {
                Option::Some(dep_node) => {
                    if dep_node.changed_at.raw() > verified_at.raw() {
                        deps_clean = false;
                    }
                }
                Option::None => {
                    deps_clean = false;
                }
            }
        }
        let _ = visiting.pop();

        let cur_rev = self.driver.current_rev;
        if deps_clean {
            if let Option::Some(ak) = artifact_opt {
                let _ = self.nodes.update(&id, |node: &mut BuildUnitNode| {
                    node.verified_at = cur_rev;
                });
                self.driver.stats.memo_hits = self.driver.stats.memo_hits.saturating_add(1u64);
                return Result::Ok(ak);
            }
        }

        // Fall back to driver memo + store hit lookup.
        let memo_key_opt = match self.driver.memos.get(&qkey) {
            Option::Some(m) => Option::Some(m.artifact_key.copy()),
            Option::None => Option::None,
        };
        if let Option::Some(mk) = memo_key_opt {
            match Store::has(mk.copy()) {
                Result::Ok(true) => {
                    let _ = self.nodes.update(&id, |node: &mut BuildUnitNode| {
                        let changed = match node.artifact_key {
                            Option::Some(prev) => !prev.eq(&mk),
                            Option::None => true,
                        };
                        node.artifact_key = Option::Some(mk.copy());
                        node.verified_at = cur_rev;
                        if changed {
                            node.changed_at = cur_rev;
                        }
                    });
                    self.driver.stats.store_hits = self.driver.stats.store_hits.saturating_add(1u64);
                    return Result::Ok(mk);
                }
                Result::Ok(false) => {}
                Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
            }
        }

        if let Option::Some(ak) = artifact_opt {
            match Store::has(ak.copy()) {
                Result::Ok(true) => {
                    let _ = self.nodes.update(&id, |node: &mut BuildUnitNode| {
                        node.verified_at = cur_rev;
                        node.changed_at = cur_rev;
                    });
                    self.driver.stats.recomputed = self.driver.stats.recomputed.saturating_add(1u64);
                    return Result::Ok(ak);
                }
                Result::Ok(false) => {}
                Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
            }
        }

        Result::Err(QueryErr::NotFound(String::from_str(
            "target artifact not materialized in store",
        )))
    }

    /// Demands target `id` at `self.current_rev()`, reusing cached results via salsa early cutoff
    /// when all upstream dependencies have `changed_at <= verified_at`.
    pub fn demand_target(
        &mut self,
        id: TargetId,
    ) -> (r: Result<ObjectKey, QueryErr>) with Store + Trace + Steps + Alloc + div
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let mut visiting = Vec::<TargetId>::new();
        self.demand_target_guarded(id, &mut visiting)
    }

    /// Records a verified checker outcome, store artifact, receipt key, and deterministic step cost
    /// on target `id` at `self.current_rev()`.
    pub fn mark_target_verified(
        &mut self,
        id: TargetId,
        status: LeafCheckerStatus,
        artifact_key: ObjectKey,
        receipt_key: Option<ObjectKey>,
        cost_steps: u64,
    ) -> (ok: bool) with Alloc + Trace
        ensures true
    {
        let cur_rev = self.driver.current_rev;
        let updated_info: Option<(QueryKey, QueryRev)> = self.nodes.update(&id, |node: &mut BuildUnitNode| -> (QueryKey, QueryRev) {
            let changed = match node.artifact_key {
                Option::Some(prev) => !prev.eq(&artifact_key),
                Option::None => true,
            };
            node.status = status;
            node.artifact_key = Option::Some(artifact_key.copy());
            node.receipt_key = receipt_key.copy();
            node.recorded_cost_steps = cost_steps;
            node.verified_at = cur_rev;
            if changed {
                node.changed_at = cur_rev;
            }
            (node.query_key.copy(), node.changed_at)
        });
        let Option::Some((qkey, changed_at)) = updated_info else {
            return false;
        };
        let memo = MemoEntry {
            key: qkey.copy(),
            deps: Vec::new(),
            verified_at: cur_rev,
            changed_at,
            artifact_key,
            cost_steps,
        };
        let _ = self.driver.memos.insert(qkey, memo);
        self.driver.stats.total_cost_steps = self.driver.stats.total_cost_steps.saturating_add(cost_steps);
        Trace::emit(10u32, id.raw());
        true
    }

    /// Updates a target's recorded deterministic `cost_steps` for future work-stealing scheduling
    /// without altering its verification status.
    pub fn record_unit_cost(&mut self, id: TargetId, cost_steps: u64) -> (updated: bool)
        ensures true
    {
        match self.nodes.update(&id, |node: &mut BuildUnitNode| {
            node.recorded_cost_steps = cost_steps;
        }) {
            Option::Some(()) => true,
            Option::None => false,
        }
    }

    /// Updates the host's advisory `StepCalibration` from a measured `(steps, elapsed_ms)` sample.
    pub fn update_calibration(&mut self, steps: u64, elapsed_ms: u64)
        requires elapsed_ms > 0u64 && steps >= elapsed_ms
        ensures self.calibration().sample_count() >= old(self).calibration().sample_count()
    {
        let sample_rate: u64 = steps / elapsed_ms;
        let clamped_sample: u64 = if sample_rate == 0u64 { 1u64 } else { sample_rate };
        if self.calibration.sample_count() == 0u64 {
            self.calibration = StepCalibration::new(clamped_sample, 1u64);
        } else {
            let prev = self.calibration.steps_per_ms();
            let blended = (prev / 4u64)
                .saturating_mul(3u64)
                .saturating_add(clamped_sample / 4u64)
                .saturating_add(((prev % 4u64) * 3u64 + (clamped_sample % 4u64)) / 4u64);
            let rate = if blended == 0u64 { 1u64 } else { blended };
            let count = self.calibration.sample_count().saturating_add(1u64);
            self.calibration = StepCalibration::new(rate, count);
        }
    }

    /// Returns every `TargetId` whose `changed_at > since_rev`, topologically ordered
    /// (dependencies before dependents) for per-commit changed-closure gates.
    pub fn changed_closure_since(&self, since_rev: QueryRev) -> (ids: Vec<TargetId>) with Alloc + div
        ensures ids.len() <= self.target_count()
    {
        let mut changed = Vec::<TargetId>::new();
        let mut idx_map = HashMap::<TargetId, usize>::new();
        for i in 0usize..self.ordered_ids.len()
            invariant changed.len() <= i
        {
            let tid = self.ordered_ids[i];
            if let Option::Some(node) = self.nodes.get(&tid) {
                if node.changed_at.raw() > since_rev.raw() {
                    let pos = changed.len();
                    let _ = idx_map.insert(tid, pos);
                    changed.push(tid);
                }
            }
        }
        let n = changed.len();
        if n <= 1usize {
            return changed;
        }

        let mut in_deg = Vec::<usize>::with_capacity(n);
        let mut dependents = Vec::<Vec<usize>>::with_capacity(n);
        for i in 0usize..n
            invariant in_deg.len() == i && dependents.len() == i
        {
            in_deg.push(0usize);
            dependents.push(Vec::new());
        }
        for i in 0usize..n {
            if let Option::Some(node) = self.nodes.get(&changed[i]) {
                let mut seen = HashMap::<usize, bool>::new();
                for d in 0usize..node.deps.len() {
                    if let Option::Some(dep_idx_ref) = idx_map.get(&node.deps[d]) {
                        let dep_idx = *dep_idx_ref;
                        if dep_idx != i && !seen.contains_key(&dep_idx) {
                            let _ = seen.insert(dep_idx, true);
                            in_deg[i] += 1usize;
                            dependents[dep_idx].push(i);
                        }
                    }
                }
            }
        }

        let mut emitted = Vec::<bool>::with_capacity(n);
        let mut queue = Vec::<usize>::new();
        for i in 0usize..n
            invariant emitted.len() == i
        {
            emitted.push(false);
            if in_deg[i] == 0usize {
                queue.push(i);
            }
        }

        let mut out = Vec::<TargetId>::with_capacity(n);
        let mut head: usize = 0usize;
        while head < queue.len() && out.len() < n
            invariant out.len() <= n
        {
            let u = queue[head];
            head += 1usize;
            if !emitted[u] {
                emitted[u] = true;
                out.push(changed[u]);
                for k in 0usize..dependents[u].len() {
                    let v = dependents[u][k];
                    if in_deg[v] > 0usize {
                        in_deg[v] -= 1usize;
                        if in_deg[v] == 0usize {
                            queue.push(v);
                        }
                    }
                }
            }
        }
        for i in 0usize..n
            invariant out.len() <= n
        {
            if !emitted[i] && out.len() < n {
                emitted[i] = true;
                out.push(changed[i]);
            }
        }
        out
    }

    /// Returns every registered theorem-requiring `TargetId` that currently lacks a theorem
    /// (`node.kind.requires_theorem() && !node.has_theorem`: always flagged red by gates).
    pub fn targets_missing_theorems(&self) -> (missing: Vec<TargetId>) with Alloc
        ensures missing.len() <= self.target_count()
    {
        let mut out: Vec<TargetId> = Vec::new();
        for i in 0usize..self.ordered_ids.len()
            invariant out.len() <= i
        {
            let tid = self.ordered_ids[i];
            if let Option::Some(node) = self.nodes.get(&tid) {
                if node.kind.requires_theorem() && !node.has_theorem {
                    out.push(tid);
                }
            }
        }
        out
    }

    /// Captures a lightweight immutable `GraphSnapshot` at `self.current_rev()`.
    pub fn snapshot(&self) -> (snap: GraphSnapshot) with Alloc
        ensures snap.rev == self.current_rev() && snap.total_targets == self.target_count()
    {
        let missing = self.targets_missing_theorems();
        GraphSnapshot {
            rev: self.driver.current_rev,
            workspace_digest: self.driver.workspace_digest.copy(),
            total_targets: self.ordered_ids.len(),
            missing_theorem_targets: missing.len(),
            query_stats: self.driver.stats.copy(),
        }
    }

    /// Borrows the ordered slice of all registered `TargetId`s.
    pub fn all_target_ids(&self) -> (ids: &[TargetId])
        ensures ids.len() == self.target_count()
    {
        self.ordered_ids.as_slice()
    }

    /// Exposes a memo entry lookup delegated to `self.driver` for `tools/query` and `sched.tl`.
    pub fn get_memo(&self, key: &QueryKey) -> (m: Option<&MemoEntry>)
        ensures true
    {
        self.driver.memos.get(key)
    }

    /// Exposes dual-interface hash lookup for `fun_id` delegated to `self.driver`.
    pub fn get_dual_ifaces(&self, fun_id: FunId) -> (d: Option<&DualIfaceHashes>)
        ensures true
    {
        self.driver.dual_ifaces.get(&fun_id)
    }
}

// ---- Hole-6 & Gate-Soundness Laws -------------------------------------------------------------------

/// Any `Law`, `Obligation`, `Certificate`, or `LinkedImage` target with `!has_theorem`
/// is NEVER green under ANY gate tier.
#[simp]
pub law missing_theorem_target_is_always_red(node: BuildUnitNode, gate: GateKind)
    requires node.kind.requires_theorem() && !node.has_theorem
    ensures !target_is_green_for_gate(&node, gate)
    by crush([target_is_green_for_gate]);

/// A `LearnLeanResident` status can never make a theorem-requiring target green for `PerCommit`,
/// `Nightly`, or `Release` gates.
#[simp]
pub law resident_status_never_green_for_counted_gates(node: BuildUnitNode, gate: GateKind)
    requires node.kind.requires_theorem()
    requires node.status == LeafCheckerStatus::LearnLeanResident
    requires gate != GateKind::EditLoop
    ensures !target_is_green_for_gate(&node, gate)
    by crush([target_is_green_for_gate, LeafCheckerStatus::satisfies_gate]);
