//! Cost-weighted work-stealing scheduler with zero shard barriers (`tools/server/sched.tl`).:
//!
//! - Schedules individual build targets (`TargetId`s: items, obligations, laws, per-function
//!   certificates, external checker units, and policy lints) across `WorkerLaneId` execution lanes
//!   using **recorded-cost work stealing** with **ZERO shard barriers**.
//! - Avoids the coarse shard-barrier straggler penalty (~6 s fixed overhead per shard where
//!   an entire stage waited for its slowest shard): as soon as any task completes, every dependent
//!   whose `remaining_deps` drops to `0` enters the ready queue immediately and can be stolen by
//!   any idle lane.
//! - Uses deterministic recorded `cost_steps` (and bottom-up critical-path step weights) to
//!   prioritize the heaviest obligations and per-function certificates first (Longest Processing
//!   Time / critical-path priority), keeping tail latency flat across cores and remote `remote`
//!   workers.
//! - Maintains `CostHistory` mapping `QueryKey -> smoothed_cost_steps` across build revisions so
//!   scheduling weights improve automatically without ever depending on noisy wall-clock timers.

use crate::graph::{ServerGraph, TargetId, TargetKind};
use compiler::driver::queries::QueryKey;
use door::types::Digest;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Trace;
use std::hash::{Hash, Hasher};
use tactics_api::attrs::simp;

// ---- Lane Identity, Task Class & Task State ---------------------------------------------------------

/// Zero-based execution lane identifier inside `WorkStealingScheduler`.
pub struct WorkerLaneId(pub u32);

impl WorkerLaneId {
    /// Constructs a `WorkerLaneId` from raw index `raw`.
    pub open(pub) fn from_raw(raw: u32) -> (id: WorkerLaneId)
        ensures id.0 == raw
    {
        WorkerLaneId(raw)
    }

    /// Raw zero-based lane index.
    pub open(pub) fn index(self) -> (idx: usize)
        ensures idx == (self.0 as usize)
    {
        self.0 as usize
    }
}

impl Copy for WorkerLaneId {
    open(pub) fn copy(&self) -> (r: WorkerLaneId)
        ensures r == *self
    {
        WorkerLaneId(self.0)
    }
}

impl Clone for WorkerLaneId {
    open(pub) fn clone(&self) -> (c: WorkerLaneId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WorkerLaneId {
    open(pub) fn eq(&self, other: &WorkerLaneId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([WorkerLaneId::eq]);
}

impl Ord for WorkerLaneId {
    open(pub) fn cmp(&self, other: &WorkerLaneId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([WorkerLaneId::cmp]);
    law cmp_antisym(a, b) by crush([WorkerLaneId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([WorkerLaneId::cmp]);
}

impl Hash for WorkerLaneId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

/// Execution queue class used for locality grouping and worker-pool routing.
pub enum TaskClass {
    /// Front-end lex, parse, expand, typecheck, and Core₀ elaboration.
    FrontElab,
    /// Proof obligation or law tactic dispatch inside a sandboxed tactic worker.
    ProofObligation,
    /// Per-function compiler certification (4 checks/fn: `inst`, `CoreMir`, `MirMach`, `layout`).
    FunctionCert,
    /// Supervised external kernel checker batch or prefix run (`lean-gen` / `tl-replay` / `nanoda`).
    ExternalChecker,
    /// Whole-program linking, `link_check`/`data_check`, and `CheckExeBundle` assembly.
    LinkAndImage,
    /// Userland `#[lint]` and `#[metric]` policy checks over `compiler::query::Queries`.
    PolicyLint,
}

impl TaskClass {
    /// Canonical single-byte discriminant (`0..=5`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 5u8
    {
        match self {
            TaskClass::FrontElab => 0u8,
            TaskClass::ProofObligation => 1u8,
            TaskClass::FunctionCert => 2u8,
            TaskClass::ExternalChecker => 3u8,
            TaskClass::LinkAndImage => 4u8,
            TaskClass::PolicyLint => 5u8,
        }
    }

    /// Maps a `TargetKind` to its default scheduling `TaskClass`.
    pub open(pub) fn from_target_kind(kind: TargetKind) -> (c: TaskClass)
        ensures true
    {
        match kind {
            TargetKind::Item => TaskClass::FrontElab,
            TargetKind::Obligation | TargetKind::Law => TaskClass::ProofObligation,
            TargetKind::Certificate | TargetKind::ObjectFile => TaskClass::FunctionCert,
            TargetKind::LinkedImage => TaskClass::LinkAndImage,
        }
    }
}

impl Copy for TaskClass {
    open(pub) fn copy(&self) -> (r: TaskClass)
        ensures r == *self
    {
        match self {
            TaskClass::FrontElab => TaskClass::FrontElab,
            TaskClass::ProofObligation => TaskClass::ProofObligation,
            TaskClass::FunctionCert => TaskClass::FunctionCert,
            TaskClass::ExternalChecker => TaskClass::ExternalChecker,
            TaskClass::LinkAndImage => TaskClass::LinkAndImage,
            TaskClass::PolicyLint => TaskClass::PolicyLint,
        }
    }
}

impl Clone for TaskClass {
    open(pub) fn clone(&self) -> (c: TaskClass)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TaskClass {
    open(pub) fn eq(&self, other: &TaskClass) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([TaskClass::eq, TaskClass::tag]);
}

/// Lifecycle state of one scheduled task inside `WorkStealingScheduler`.
pub enum TaskState {
    /// Waiting on `remaining_deps > 0` upstream tasks to finish.
    Blocked,
    /// All upstream dependencies completed (`remaining_deps == 0`); eligible to claim or steal.
    Ready,
    /// Currently executing on worker lane `lane`.
    Running {
        /// Lane currently executing this task.
        lane: WorkerLaneId,
    },
    /// Completed successfully with recorded deterministic step count and advisory wall time.
    Completed {
        /// Deterministic steps spent (fed back into `CostHistory`).
        actual_steps: u64,
        /// Advisory wall-clock duration in milliseconds.
        wall_ms: u64,
    },
    /// Failed during execution (`cacheable == false` for watchdog wall timeouts).
    Failed {
        /// Whether the failure is deterministic and eligible for the failure cache.
        cacheable: bool,
    },
    /// Cancelled because an upstream dependency failed.
    Cancelled,
}

impl Copy for TaskState {
    open(pub) fn copy(&self) -> (r: TaskState)
        ensures r == *self
    {
        match self {
            TaskState::Blocked => TaskState::Blocked,
            TaskState::Ready => TaskState::Ready,
            TaskState::Running { lane } => TaskState::Running { lane: *lane },
            TaskState::Completed { actual_steps, wall_ms } => TaskState::Completed {
                actual_steps: *actual_steps,
                wall_ms: *wall_ms,
            },
            TaskState::Failed { cacheable } => TaskState::Failed { cacheable: *cacheable },
            TaskState::Cancelled => TaskState::Cancelled,
        }
    }
}

impl Clone for TaskState {
    open(pub) fn clone(&self) -> (c: TaskState)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TaskState {
    open(pub) fn eq(&self, other: &TaskState) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (TaskState::Blocked, TaskState::Blocked)
            | (TaskState::Ready, TaskState::Ready)
            | (TaskState::Cancelled, TaskState::Cancelled) => true,
            (TaskState::Running { lane: a }, TaskState::Running { lane: b }) => *a == *b,
            (
                TaskState::Completed { actual_steps: sa, wall_ms: wa },
                TaskState::Completed { actual_steps: sb, wall_ms: wb },
            ) => *sa == *sb && *wa == *wb,
            (TaskState::Failed { cacheable: a }, TaskState::Failed { cacheable: b }) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([TaskState::eq]);
}

/// One schedulable unit in the barrier-free DAG.
pub struct SchedTask {
    /// Build-graph target identifier.
    pub target: TargetId,
    /// Canonical query key used to look up and update `CostHistory`.
    pub query_key: QueryKey,
    /// Execution class for worker routing.
    pub class: TaskClass,
    /// Recorded deterministic step cost estimate (default `1` when never previously run).
    pub estimated_cost_steps: u64,
    /// Bottom-up critical-path cost (`estimated_cost_steps + max(dependent critical path)`).
    pub critical_path_steps: u64,
    /// Total number of direct upstream dependencies.
    pub dep_count: u32,
    /// Count of unfinished upstream dependencies (`0` iff eligible to enter `Ready`).
    pub remaining_deps: u32,
    /// Direct downstream dependents unlocked immediately upon completion (zero barrier).
    pub dependents: Vec<TargetId>,
    /// Locality digest grouping related checker units into ~1 s batches.
    pub locality_group: Digest,
    /// Whether this hermetic task may be offloaded to remote `remote` workers.
    pub remote_offload_ok: bool,
    /// Current lifecycle state.
    pub state: TaskState,
}

impl Drop for SchedTask {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SchedTask {
            target: _,
            query_key: _,
            class: _,
            estimated_cost_steps: _,
            critical_path_steps: _,
            dep_count: _,
            remaining_deps: _,
            dependents,
            locality_group: _,
            remote_offload_ok: _,
            state: _,
        } = self;
        let _ = dependents;
    }
}

/// Pure readiness predicate: a task may be claimed or stolen ONLY when `remaining_deps == 0`
/// and `state == TaskState::Ready`.
pub open(pub) fn task_is_claimable(task: &SchedTask) -> (ok: bool)
    ensures ok <==> (task.remaining_deps == 0u32 && task.state == TaskState::Ready)
{
    task.remaining_deps == 0u32 && task.state == TaskState::Ready
}

/// Deterministic scheduling priority score: heavier critical-path tasks execute first so tail
/// stragglers start immediately without shard barriers.
pub open(pub) fn task_priority_weight(task: &SchedTask) -> (w: u64)
    ensures w >= task.estimated_cost_steps && w >= task.critical_path_steps
{
    if task.critical_path_steps >= task.estimated_cost_steps {
        task.critical_path_steps
    } else {
        task.estimated_cost_steps
    }
}

// ---- Per-Lane Deque, Cost History, Steal Outcome & Telemetry ----------------------------------------

/// Per-lane ready work deque storing `(TargetId, priority_weight)` entries sorted so the owner
/// claims high-weight local tasks while idle thieves steal heavyweight steerable work.
pub struct WorkDeque {
    lane: WorkerLaneId,
    entries: Vec<(TargetId, u64)>,
    queued_cost_steps: u64,
}

impl Drop for WorkDeque {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WorkDeque { lane: _, entries, queued_cost_steps: _ } = self;
        let _ = entries;
    }
}

impl WorkDeque {
    /// Constructs an empty ready deque bound to `lane`.
    pub fn new(lane: WorkerLaneId) -> (d: WorkDeque)
        ensures d.lane() == lane && d.len() == 0usize && d.queued_cost() == 0u64
    {
        WorkDeque {
            lane,
            entries: Vec::new(),
            queued_cost_steps: 0u64,
        }
    }

    /// Owning lane bound to `self`.
    pub fn lane(&self) -> (l: WorkerLaneId)
        ensures true
    {
        self.lane
    }

    /// Number of ready tasks currently queued in `self`.
    pub fn len(&self) -> (n: usize)
        ensures true
    {
        self.entries.len()
    }

    /// Whether `self` holds zero ready tasks.
    pub open(pub) fn is_empty(&self) -> (e: bool)
        ensures e <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Total estimated step cost currently queued in `self`.
    pub fn queued_cost(&self) -> (c: u64)
        ensures true
    {
        self.queued_cost_steps
    }

    /// Pushes `(target, weight)` into `self`, accumulating `queued_cost_steps`.
    pub fn push(&mut self, target: TargetId, weight: u64) with Alloc
        ensures self.len() == old(self).len() + 1usize
    {
        self.entries.push((target, weight));
        self.queued_cost_steps = self.queued_cost_steps.saturating_add(weight);
    }

    /// Pops the highest-weight ready task for the owning lane.
    pub fn pop_heaviest(&mut self) -> (r: Option<(TargetId, u64)>)
        ensures match r {
            Option::Some(_) => self.len() + 1usize == old(self).len(),
            Option::None => old(self).len() == 0usize && self.len() == 0usize,
        }
    {
        if self.entries.is_empty() {
            return Option::None;
        }
        let mut best_idx: usize = 0usize;
        for i in 1usize..self.entries.len()
            invariant best_idx < self.entries.len()
        {
            let cur = self.entries[i];
            let best = self.entries[best_idx];
            if cur.1 > best.1 || (cur.1 == best.1 && cur.0.raw() < best.0.raw()) {
                best_idx = i;
            }
        }
        let item = self.entries.swap_remove(best_idx);
        self.queued_cost_steps = self.queued_cost_steps.saturating_sub(item.1);
        Option::Some(item)
    }

    /// Steals one ready task from this deque on behalf of an idle sibling lane.
    pub fn steal_one(&mut self) -> (r: Option<(TargetId, u64)>)
        ensures match r {
            Option::Some(_) => self.len() + 1usize == old(self).len(),
            Option::None => old(self).len() == 0usize && self.len() == 0usize,
        }
    {
        if self.entries.is_empty() {
            return Option::None;
        }
        let mut best_idx: usize = 0usize;
        for i in 1usize..self.entries.len()
            invariant best_idx < self.entries.len()
        {
            let cur = self.entries[i];
            let best = self.entries[best_idx];
            if cur.1 > best.1 || (cur.1 == best.1 && cur.0.raw() < best.0.raw()) {
                best_idx = i;
            }
        }
        let item = self.entries.swap_remove(best_idx);
        self.queued_cost_steps = self.queued_cost_steps.saturating_sub(item.1);
        Option::Some(item)
    }
}

/// Outcome of requesting the next unit of work for `lane`.
pub enum StealOutcome {
    /// Claimed a ready task from `lane`'s own local deque.
    ClaimedLocal(TargetId),
    /// Stole a ready task from overloaded sibling `from_lane`.
    Stolen {
        /// Stolen target identifier.
        target: TargetId,
        /// Victim lane from which `target` was stolen.
        from_lane: WorkerLaneId,
    },
    /// No task is currently ready, though upstream tasks are still running.
    WaitForDeps,
    /// All scheduled tasks in the DAG have finished (`Completed`, `Failed`, or `Cancelled`).
    AllDone,
}

impl Copy for StealOutcome {
    open(pub) fn copy(&self) -> (r: StealOutcome)
        ensures r == *self
    {
        match self {
            StealOutcome::ClaimedLocal(t) => StealOutcome::ClaimedLocal(*t),
            StealOutcome::Stolen { target, from_lane } => StealOutcome::Stolen {
                target: *target,
                from_lane: *from_lane,
            },
            StealOutcome::WaitForDeps => StealOutcome::WaitForDeps,
            StealOutcome::AllDone => StealOutcome::AllDone,
        }
    }
}

impl Clone for StealOutcome {
    open(pub) fn clone(&self) -> (c: StealOutcome)
        ensures c == *self
    {
        self.copy()
    }
}

/// Persistent deterministic cost history keyed by `QueryKey`.
pub struct CostHistory {
    recorded: HashMap<QueryKey, u64>,
}

impl Drop for CostHistory {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CostHistory { recorded } = self;
        let _ = recorded;
    }
}

impl CostHistory {
    /// Creates an empty `CostHistory`.
    pub fn new() -> (h: CostHistory)
        ensures h.len() == 0usize
    {
        CostHistory { recorded: HashMap::new() }
    }

    /// Number of queries with recorded deterministic step costs.
    pub fn len(&self) -> (n: usize)
        ensures true
    {
        self.recorded.len()
    }

    /// Looks up the recorded cost estimate for `key`, defaulting to `fallback_steps` on miss.
    pub fn estimate(&self, key: &QueryKey, fallback_steps: u64) -> (steps: u64)
        ensures steps >= 1u64 || fallback_steps == 0u64
    {
        match self.recorded.get(key) {
            Option::Some(v) => *v,
            Option::None => fallback_steps,
        }
    }

    /// Records a newly measured deterministic step count for `key` (exponentially smoothed with
    /// prior observations so one-off anomalies do not thrash lane assignments).
    pub fn record(&mut self, key: QueryKey, actual_steps: u64) with Alloc
        ensures self.len() >= old(self).len()
    {
        let sample: u64 = if actual_steps == 0u64 { 1u64 } else { actual_steps };
        let next_val: u64 = match self.recorded.get(&key) {
            Option::Some(prev_ref) => {
                let prev = *prev_ref;
                let base = (prev / 4u64)
                    .saturating_mul(3u64)
                    .saturating_add(sample / 4u64);
                let rem = ((prev % 4u64) * 3u64 + (sample % 4u64)) / 4u64;
                let smoothed = base.saturating_add(rem);
                if smoothed == 0u64 { 1u64 } else { smoothed }
            }
            Option::None => sample,
        };
        let _ = self.recorded.insert(key, next_val);
    }
}

/// Scheduler configuration parameters.
pub struct SchedulerConfig {
    /// Number of concurrent local worker lanes (`>= 1`).
    lane_count: u32,
    /// Optional count of remote `remote` offload lanes (`0` when local-only).
    remote_lane_count: u32,
    /// Default fallback step estimate for unseen queries (`>= 1`).
    default_unseen_steps: u64,
    /// When `true`, abort downstream dependents of a failed task (`fail_fast = false` reports all
    /// failures per run,).
    fail_fast: bool,
} invariant {
    self.lane_count >= 1u32 && self.default_unseen_steps >= 1u64
}

impl Copy for SchedulerConfig {
    open fn copy(&self) -> (r: SchedulerConfig)
        ensures r == *self
    {
        SchedulerConfig {
            lane_count: self.lane_count,
            remote_lane_count: self.remote_lane_count,
            default_unseen_steps: self.default_unseen_steps,
            fail_fast: self.fail_fast,
        }
    }
}

impl Clone for SchedulerConfig {
    open fn clone(&self) -> (c: SchedulerConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl SchedulerConfig {
    /// Constructs a validated `SchedulerConfig`.
    pub fn new(
        lane_count: u32,
        remote_lane_count: u32,
        default_unseen_steps: u64,
        fail_fast: bool,
    ) -> (cfg: SchedulerConfig)
        requires lane_count >= 1u32 && default_unseen_steps >= 1u64
        ensures cfg.lane_count() == lane_count
            && cfg.remote_lane_count() == remote_lane_count
            && cfg.default_unseen_steps() == default_unseen_steps
            && cfg.fail_fast() == fail_fast
    {
        SchedulerConfig {
            lane_count,
            remote_lane_count,
            default_unseen_steps,
            fail_fast,
        }
    }

    /// Number of concurrent local worker lanes (`>= 1`).
    pub fn lane_count(&self) -> (n: u32)
        ensures n >= 1u32
    {
        self.lane_count
    }

    /// Number of remote `remote` offload lanes (`0` when local-only).
    pub fn remote_lane_count(&self) -> (n: u32)
        ensures true
    {
        self.remote_lane_count
    }

    /// Default fallback step estimate for unseen queries (`>= 1`).
    pub fn default_unseen_steps(&self) -> (s: u64)
        ensures s >= 1u64
    {
        self.default_unseen_steps
    }

    /// Whether downstream dependents abort on first failure (`false` reports all failures).
    pub fn fail_fast(&self) -> (b: bool)
        ensures true
    {
        self.fail_fast
    }

    /// Standard barrier-free local configuration with `lane_count >= 1` lanes and report-all-errors
    /// semantics (`fail_fast = false`).
    pub fn local_default(lane_count: u32) -> (cfg: SchedulerConfig)
        requires lane_count >= 1u32
        ensures cfg.lane_count() == lane_count
            && cfg.remote_lane_count() == 0u32
            && cfg.default_unseen_steps() == 10_000u64
            && !cfg.fail_fast()
    {
        SchedulerConfig {
            lane_count,
            remote_lane_count: 0u32,
            default_unseen_steps: 10_000u64,
            fail_fast: false,
        }
    }
}

/// Cumulative work-stealing telemetry counters (`barrier_count` is strictly `0`).
pub struct SchedulerStats {
    /// Total tasks submitted to the scheduler.
    tasks_submitted: u64,
    /// Total tasks completed cleanly.
    tasks_completed: u64,
    /// Total tasks that failed.
    tasks_failed: u64,
    /// Total tasks cancelled due to upstream failure.
    tasks_cancelled: u64,
    /// Successful cross-lane work steals.
    steals_succeeded: u64,
    /// Total steal probes attempted across sibling deques.
    steals_attempted: u64,
    /// Sum of deterministic steps across all completed tasks.
    total_actual_steps: u64,
    /// Count of global shard barriers executed (invariant: ALWAYS `0u64`).
    barrier_count: u64,
} invariant {
    self.barrier_count == 0u64
}

impl Copy for SchedulerStats {
    open fn copy(&self) -> (r: SchedulerStats)
        ensures r == *self
    {
        SchedulerStats {
            tasks_submitted: self.tasks_submitted,
            tasks_completed: self.tasks_completed,
            tasks_failed: self.tasks_failed,
            tasks_cancelled: self.tasks_cancelled,
            steals_succeeded: self.steals_succeeded,
            steals_attempted: self.steals_attempted,
            total_actual_steps: self.total_actual_steps,
            barrier_count: self.barrier_count,
        }
    }
}

impl Clone for SchedulerStats {
    open fn clone(&self) -> (c: SchedulerStats)
        ensures c == *self
    {
        self.copy()
    }
}

impl SchedulerStats {
    /// Zeroed scheduler telemetry with `barrier_count == 0`.
    pub fn zero() -> (s: SchedulerStats)
        ensures s.tasks_submitted() == 0u64
            && s.tasks_completed() == 0u64
            && s.steals_succeeded() == 0u64
            && s.barrier_count() == 0u64
    {
        SchedulerStats {
            tasks_submitted: 0u64,
            tasks_completed: 0u64,
            tasks_failed: 0u64,
            tasks_cancelled: 0u64,
            steals_succeeded: 0u64,
            steals_attempted: 0u64,
            total_actual_steps: 0u64,
            barrier_count: 0u64,
        }
    }

    /// Total tasks submitted to the scheduler.
    pub fn tasks_submitted(&self) -> (n: u64)
        ensures true
    {
        self.tasks_submitted
    }

    /// Total tasks completed cleanly.
    pub fn tasks_completed(&self) -> (n: u64)
        ensures true
    {
        self.tasks_completed
    }

    /// Total tasks that failed.
    pub fn tasks_failed(&self) -> (n: u64)
        ensures true
    {
        self.tasks_failed
    }

    /// Total tasks cancelled due to upstream failure.
    pub fn tasks_cancelled(&self) -> (n: u64)
        ensures true
    {
        self.tasks_cancelled
    }

    /// Successful cross-lane work steals.
    pub fn steals_succeeded(&self) -> (n: u64)
        ensures true
    {
        self.steals_succeeded
    }

    /// Total steal probes attempted across sibling deques.
    pub fn steals_attempted(&self) -> (n: u64)
        ensures true
    {
        self.steals_attempted
    }

    /// Sum of deterministic steps across all completed tasks.
    pub fn total_actual_steps(&self) -> (n: u64)
        ensures true
    {
        self.total_actual_steps
    }

    /// Count of global shard barriers executed (always strictly `0u64`).
    pub fn barrier_count(&self) -> (b: u64)
        ensures b == 0u64
    {
        self.barrier_count
    }
}

/// Errors returned while enqueueing or advancing the work-stealing DAG.
pub enum SchedErr {
    /// Invalid worker lane index (`lane >= total_lanes`).
    InvalidLane(WorkerLaneId),
    /// Submitted target referenced an unknown or duplicate `TargetId`.
    UnknownTarget(TargetId),
    /// Dependency cycle detected while computing critical-path weights.
    CycleDetected(TargetId),
    /// Attempted to complete or fail a task not currently in `TaskState::Running`.
    TaskNotRunning(TargetId),
}

// ---- `WorkStealingScheduler` ------------------------------------------------------------------------

/// Barrier-free recorded-cost work-stealing scheduler.
pub struct WorkStealingScheduler {
    cfg: SchedulerConfig,
    tasks: HashMap<TargetId, SchedTask>,
    deques: Vec<WorkDeque>,
    history: CostHistory,
    stats: SchedulerStats,
    active_running: u64,
} invariant {
    self.stats.barrier_count == 0u64
        && self.deques.len() == (self.cfg.lane_count as usize) + (self.cfg.remote_lane_count as usize)
}

impl Drop for WorkStealingScheduler {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WorkStealingScheduler {
            cfg: _,
            tasks,
            deques,
            history,
            stats: _,
            active_running: _,
        } = self;
        let _ = (tasks, deques, history);
    }
}

impl WorkStealingScheduler {
    /// Creates an empty `WorkStealingScheduler` with `cfg.lane_count() + cfg.remote_lane_count()`
    /// per-lane ready deques and zero shard barriers.
    pub fn new(cfg: SchedulerConfig, history: CostHistory) -> (s: WorkStealingScheduler) with Alloc
        requires (cfg.lane_count() as u64) + (cfg.remote_lane_count() as u64) <= (u32::MAX as u64)
        ensures s.stats().barrier_count() == 0u64
            && s.active_running() == 0u64
            && s.total_lanes() == (cfg.lane_count() as usize) + (cfg.remote_lane_count() as usize)
    {
        let total = (cfg.lane_count + cfg.remote_lane_count) as usize;
        let mut deques: Vec<WorkDeque> = Vec::with_capacity(total);
        for i in 0usize..total
            invariant deques.len() == i
        {
            deques.push(WorkDeque::new(WorkerLaneId::from_raw(u32::narrow(i))));
        }
        WorkStealingScheduler {
            cfg,
            tasks: HashMap::new(),
            deques,
            history,
            stats: SchedulerStats::zero(),
            active_running: 0u64,
        }
    }

    /// Returns a copy of cumulative scheduler telemetry (`barrier_count() == 0` always).
    pub fn stats(&self) -> (st: SchedulerStats)
        ensures st.barrier_count() == 0u64
    {
        self.stats.copy()
    }

    /// Returns the number of tasks currently executing on worker lanes.
    pub fn active_running(&self) -> (n: u64)
        ensures true
    {
        self.active_running
    }

    /// Returns the total number of execution lanes (local + remote offload).
    pub fn total_lanes(&self) -> (n: usize)
        ensures n >= 1usize
    {
        self.deques.len()
    }

    /// Selects the least-loaded deque index eligible for `remote_offload_ok`.
    fn pick_lightest_lane(&self, remote_offload_ok: bool) -> (idx: usize)
        requires self.deques.len() >= 1usize
        ensures idx < self.deques.len()
    {
        let local_end: usize = self.cfg.lane_count as usize;
        let bound: usize = if remote_offload_ok || local_end == 0usize || local_end > self.deques.len() {
            self.deques.len()
        } else {
            local_end
        };
        let mut best: usize = 0usize;
        for i in 1usize..bound
            invariant best < self.deques.len()
        {
            if self.deques[i].queued_cost() < self.deques[best].queued_cost() {
                best = i;
            }
        }
        best
    }

    /// Populates the scheduler directly from a `ServerGraph`'s requested `targets`, computing
    /// bottom-up critical-path step weights from `self.history` and pushing all `0`-dependency
    /// roots immediately onto least-loaded lanes (zero shard barriers).
    pub fn enqueue_from_graph(
        &mut self,
        graph: &ServerGraph,
        targets: &[TargetId],
    ) -> (r: Result<usize, SchedErr>) with Trace + Alloc + div
        ensures match r {
            Result::Ok(n) => n == targets.len() && self.stats().barrier_count() == 0u64,
            Result::Err(_) => true,
        }
    {
        let n = targets.len();
        if n == 0usize {
            return Result::Ok(0usize);
        }
        let mut idx_map = HashMap::<TargetId, usize>::with_capacity(n);
        for i in 0usize..n {
            let tid = targets[i];
            if self.tasks.contains_key(&tid) || idx_map.contains_key(&tid) {
                return Result::Err(SchedErr::UnknownTarget(tid));
            }
            if graph.get_target(tid).is_none() {
                return Result::Err(SchedErr::UnknownTarget(tid));
            }
            let _ = idx_map.insert(tid, i);
        }

        let mut in_deg = Vec::<u32>::with_capacity(n);
        let mut dependents = Vec::<Vec<usize>>::with_capacity(n);
        let mut est_costs = Vec::<u64>::with_capacity(n);
        for i in 0usize..n
            invariant in_deg.len() == i && dependents.len() == i && est_costs.len() == i
        {
            in_deg.push(0u32);
            dependents.push(Vec::new());
            let fallback = match graph.get_target(targets[i]) {
                Option::Some(node) => {
                    if node.recorded_cost_steps > 0u64 {
                        node.recorded_cost_steps
                    } else {
                        self.cfg.default_unseen_steps
                    }
                }
                Option::None => self.cfg.default_unseen_steps,
            };
            let est = match graph.get_target(targets[i]) {
                Option::Some(node) => self.history.estimate(&node.query_key, fallback),
                Option::None => fallback,
            };
            est_costs.push(if est == 0u64 { 1u64 } else { est });
        }

        // Wire edges restricted to the requested `targets` subgraph.
        for i in 0usize..n {
            if let Option::Some(node) = graph.get_target(targets[i]) {
                let mut seen_dep = HashMap::<usize, bool>::new();
                for d in 0usize..node.deps.len() {
                    let dep_tid = node.deps[d];
                    if let Option::Some(dep_idx_ref) = idx_map.get(&dep_tid) {
                        let dep_idx = *dep_idx_ref;
                        if dep_idx == i {
                            return Result::Err(SchedErr::CycleDetected(targets[i]));
                        }
                        if !seen_dep.contains_key(&dep_idx) {
                            let _ = seen_dep.insert(dep_idx, true);
                            in_deg[i] = in_deg[i].saturating_add(1u32);
                            dependents[dep_idx].push(i);
                        }
                    }
                }
            }
        }

        // Topological sort via Kahn's algorithm to detect cycles and compute critical paths.
        let mut rem_deg = Vec::<u32>::with_capacity(n);
        let mut queue = Vec::<usize>::new();
        for i in 0usize..n {
            rem_deg.push(in_deg[i]);
            if in_deg[i] == 0u32 {
                queue.push(i);
            }
        }
        let mut topo = Vec::<usize>::with_capacity(n);
        let mut head: usize = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1usize;
            topo.push(u);
            for k in 0usize..dependents[u].len() {
                let v = dependents[u][k];
                if rem_deg[v] > 0u32 {
                    rem_deg[v] -= 1u32;
                    if rem_deg[v] == 0u32 {
                        queue.push(v);
                    }
                }
            }
        }
        if topo.len() != n {
            for i in 0usize..n {
                if rem_deg[i] > 0u32 {
                    return Result::Err(SchedErr::CycleDetected(targets[i]));
                }
            }
            return Result::Err(SchedErr::CycleDetected(targets[0usize]));
        }

        // Bottom-up critical-path step weights in reverse topological order.
        let mut cp_costs = Vec::<u64>::with_capacity(n);
        for i in 0usize..n {
            cp_costs.push(est_costs[i]);
        }
        let mut rev_idx: usize = n;
        while rev_idx > 0usize
            invariant rev_idx <= n
            decreases rev_idx
        {
            rev_idx -= 1usize;
            let u = topo[rev_idx];
            let mut max_child_cp: u64 = 0u64;
            for k in 0usize..dependents[u].len() {
                let v = dependents[u][k];
                if cp_costs[v] > max_child_cp {
                    max_child_cp = cp_costs[v];
                }
            }
            cp_costs[u] = est_costs[u].saturating_add(max_child_cp);
        }

        for i in 0usize..n {
            let tid = targets[i];
            let Option::Some(node) = graph.get_target(tid) else {
                return Result::Err(SchedErr::UnknownTarget(tid));
            };
            let class = TaskClass::from_target_kind(node.kind);
            let mut dep_tids = Vec::<TargetId>::with_capacity(dependents[i].len());
            for k in 0usize..dependents[i].len() {
                dep_tids.push(targets[dependents[i][k]]);
            }
            let remote_ok = self.cfg.remote_lane_count > 0u32
                && (class == TaskClass::ProofObligation || class == TaskClass::FunctionCert);
            let state = if in_deg[i] == 0u32 {
                TaskState::Ready
            } else {
                TaskState::Blocked
            };
            let task = SchedTask {
                target: tid,
                query_key: node.query_key.copy(),
                class,
                estimated_cost_steps: est_costs[i],
                critical_path_steps: cp_costs[i],
                dep_count: in_deg[i],
                remaining_deps: in_deg[i],
                dependents: dep_tids,
                locality_group: node.locality_group.copy(),
                remote_offload_ok: remote_ok,
                state,
            };
            self.submit_task(task)?;
        }
        Trace::label("sched:enqueue_from_graph");
        Result::Ok(n)
    }

    /// Submits a single `SchedTask` into the DAG, immediately placing it into the lightest lane's
    /// ready deque when `task.remaining_deps == 0`.
    pub fn submit_task(&mut self, task: SchedTask) -> (r: Result<(), SchedErr>) with Alloc
        ensures self.stats().barrier_count() == 0u64
    {
        if self.tasks.contains_key(&task.target) {
            return Result::Err(SchedErr::UnknownTarget(task.target));
        }
        let mut task = task;
        if task.remaining_deps == 0u32 && task.state == TaskState::Blocked {
            task.state = TaskState::Ready;
        }
        let tid = task.target;
        let ready = task_is_claimable(&task);
        let weight = task_priority_weight(&task);
        let remote_ok = task.remote_offload_ok;
        let _ = self.tasks.insert(tid, task);
        self.stats.tasks_submitted = self.stats.tasks_submitted.saturating_add(1u64);
        if ready {
            let lane_idx = self.pick_lightest_lane(remote_ok);
            self.deques[lane_idx].push(tid, weight);
        }
        Result::Ok(())
    }

    /// Claims the next ready task for `lane`: pops the heaviest ready task from `lane`'s local
    /// deque first, or steals from the heaviest overloaded sibling lane when local is empty.
    pub fn next_for_lane(
        &mut self,
        lane: WorkerLaneId,
    ) -> (r: Result<StealOutcome, SchedErr>) with Trace + Alloc
        ensures self.stats().barrier_count() == 0u64
    {
        let lane_idx = lane.index();
        if lane_idx >= self.deques.len() {
            return Result::Err(SchedErr::InvalidLane(lane));
        }
        // 1. Try claiming from our own local ready deque first.
        let local_n = self.deques[lane_idx].len();
        for _ in 0usize..local_n {
            let Option::Some((tid, _w)) = self.deques[lane_idx].pop_heaviest() else {
                break;
            };
            let claimed = match self.tasks.update(&tid, |t: &mut SchedTask| -> bool {
                if task_is_claimable(t) {
                    t.state = TaskState::Running { lane };
                    true
                } else {
                    false
                }
            }) {
                Option::Some(ok) => ok,
                Option::None => false,
            };
            if claimed {
                self.active_running = self.active_running.saturating_add(1u64);
                Trace::emit(1u32, tid.raw());
                return Result::Ok(StealOutcome::ClaimedLocal(tid));
            }
        }

        // 2. Local deque empty: steal from the heaviest overloaded sibling lane.
        let total_lanes = self.deques.len();
        for _ in 0usize..total_lanes {
            let mut victim_opt: Option<usize> = Option::None;
            let mut best_cost: u64 = 0u64;
            for i in 0usize..total_lanes {
                if i != lane_idx && !self.deques[i].is_empty() {
                    let c = self.deques[i].queued_cost();
                    let pick = match victim_opt {
                        Option::None => true,
                        Option::Some(_) => c > best_cost,
                    };
                    if pick {
                        victim_opt = Option::Some(i);
                        best_cost = c;
                    }
                }
            }
            let Option::Some(victim) = victim_opt else {
                break;
            };
            self.stats.steals_attempted = self.stats.steals_attempted.saturating_add(1u64);
            let Option::Some((tid, _w)) = self.deques[victim].steal_one() else {
                continue;
            };
            let claimed = match self.tasks.update(&tid, |t: &mut SchedTask| -> bool {
                if task_is_claimable(t) {
                    t.state = TaskState::Running { lane };
                    true
                } else {
                    false
                }
            }) {
                Option::Some(ok) => ok,
                Option::None => false,
            };
            if claimed {
                self.active_running = self.active_running.saturating_add(1u64);
                self.stats.steals_succeeded = self.stats.steals_succeeded.saturating_add(1u64);
                let from_lane = WorkerLaneId::from_raw(u32::narrow(victim));
                Trace::emit(2u32, tid.raw());
                return Result::Ok(StealOutcome::Stolen { target: tid, from_lane });
            }
        }

        if self.is_drained() {
            Result::Ok(StealOutcome::AllDone)
        } else {
            Result::Ok(StealOutcome::WaitForDeps)
        }
    }

    /// Marks `target` completed with `actual_steps` and `wall_ms`, updates `CostHistory`, and
    /// immediately decrements `remaining_deps` on every dependent — pushing newly ready dependents
    /// onto `lane`'s deque with zero global synchronization barrier.
    pub fn complete_task(
        &mut self,
        lane: WorkerLaneId,
        target: TargetId,
        actual_steps: u64,
        wall_ms: u64,
    ) -> (r: Result<Vec<TargetId>, SchedErr>) with Trace + Alloc
        ensures self.stats().barrier_count() == 0u64
    {
        let lane_idx = lane.index();
        if lane_idx >= self.deques.len() {
            return Result::Err(SchedErr::InvalidLane(lane));
        }
        let upd = self.tasks.update(&target, |t: &mut SchedTask| -> Option<(QueryKey, Vec<TargetId>)> with Alloc {
            let is_running = match t.state {
                TaskState::Running { .. } => true,
                _ => false,
            };
            if !is_running {
                return Option::None;
            }
            t.state = TaskState::Completed { actual_steps, wall_ms };
            let mut deps_out = Vec::<TargetId>::with_capacity(t.dependents.len());
            for i in 0usize..t.dependents.len() {
                deps_out.push(t.dependents[i]);
            }
            Option::Some((t.query_key.copy(), deps_out))
        });
        let Option::Some(inner) = upd else {
            return Result::Err(SchedErr::UnknownTarget(target));
        };
        let Option::Some((qkey, deps_to_unlock)) = inner else {
            return Result::Err(SchedErr::TaskNotRunning(target));
        };

        self.active_running = self.active_running.saturating_sub(1u64);
        self.stats.tasks_completed = self.stats.tasks_completed.saturating_add(1u64);
        self.stats.total_actual_steps = self.stats.total_actual_steps.saturating_add(actual_steps);
        self.history.record(qkey, actual_steps);

        let mut unlocked = Vec::<TargetId>::new();
        for i in 0usize..deps_to_unlock.len() {
            let dep_tid: TargetId = deps_to_unlock[i];
            let ready_weight = match self.tasks.update(&dep_tid, |dt: &mut SchedTask| -> Option<u64> {
                if dt.remaining_deps > 0u32 {
                    dt.remaining_deps -= 1u32;
                }
                if dt.remaining_deps == 0u32 && dt.state == TaskState::Blocked {
                    dt.state = TaskState::Ready;
                    Option::Some(task_priority_weight(dt))
                } else {
                    Option::None
                }
            }) {
                Option::Some(w_opt) => w_opt,
                Option::None => Option::None,
            };
            if let Option::Some(weight) = ready_weight {
                self.deques[lane_idx].push(dep_tid, weight);
                unlocked.push(dep_tid);
            }
        }
        Trace::emit(3u32, target.raw());
        Result::Ok(unlocked)
    }

    /// Marks `target` failed (cancelling only its downstream dependents while letting independent
    /// tasks continue so every failure is reported).
    pub fn fail_task(
        &mut self,
        target: TargetId,
        cacheable: bool,
    ) -> (r: Result<Vec<TargetId>, SchedErr>) with Trace + Alloc
        ensures self.stats().barrier_count() == 0u64
    {
        let upd = self.tasks.update(&target, |t: &mut SchedTask| -> Option<Vec<TargetId>> with Alloc {
            let is_running = match t.state {
                TaskState::Running { .. } => true,
                _ => false,
            };
            if !is_running {
                return Option::None;
            }
            t.state = TaskState::Failed { cacheable };
            let mut deps_out = Vec::<TargetId>::with_capacity(t.dependents.len());
            for i in 0usize..t.dependents.len() {
                deps_out.push(t.dependents[i]);
            }
            Option::Some(deps_out)
        });
        let Option::Some(inner) = upd else {
            return Result::Err(SchedErr::UnknownTarget(target));
        };
        let Option::Some(root_deps) = inner else {
            return Result::Err(SchedErr::TaskNotRunning(target));
        };

        self.active_running = self.active_running.saturating_sub(1u64);
        self.stats.tasks_failed = self.stats.tasks_failed.saturating_add(1u64);

        let mut cancelled = Vec::<TargetId>::new();
        let mut queue = Vec::<TargetId>::new();
        for i in 0usize..root_deps.len() {
            let d: TargetId = root_deps[i];
            let did_cancel = match self.tasks.update(&d, |dt: &mut SchedTask| -> bool {
                if dt.state == TaskState::Blocked || dt.state == TaskState::Ready {
                    dt.state = TaskState::Cancelled;
                    true
                } else {
                    false
                }
            }) {
                Option::Some(ok) => ok,
                Option::None => false,
            };
            if did_cancel {
                self.stats.tasks_cancelled = self.stats.tasks_cancelled.saturating_add(1u64);
                cancelled.push(d);
                queue.push(d);
            }
        }

        let max_steps = self.tasks.len();
        let mut step: usize = 0usize;
        while step < max_steps && !queue.is_empty()
            invariant step <= max_steps
            decreases max_steps - step
        {
            step += 1usize;
            let Option::Some(cur) = queue.pop() else {
                break;
            };
            let next_deps = match self.tasks.get(&cur) {
                Option::Some(ct) => {
                    let mut out = Vec::<TargetId>::with_capacity(ct.dependents.len());
                    for j in 0usize..ct.dependents.len() {
                        out.push(ct.dependents[j]);
                    }
                    out
                }
                Option::None => Vec::new(),
            };
            for j in 0usize..next_deps.len() {
                let d = next_deps[j];
                let did_cancel = match self.tasks.update(&d, |dt: &mut SchedTask| -> bool {
                    if dt.state == TaskState::Blocked || dt.state == TaskState::Ready {
                        dt.state = TaskState::Cancelled;
                        true
                    } else {
                        false
                    }
                }) {
                    Option::Some(ok) => ok,
                    Option::None => false,
                };
                if did_cancel {
                    self.stats.tasks_cancelled = self.stats.tasks_cancelled.saturating_add(1u64);
                    cancelled.push(d);
                    queue.push(d);
                }
            }
        }
        Trace::emit(4u32, target.raw());
        Result::Ok(cancelled)
    }

    /// Returns `true` iff every submitted task has reached a terminal state (`Completed`, `Failed`,
    /// or `Cancelled`) and zero tasks remain running.
    pub fn is_drained(&self) -> (done: bool)
        ensures done ==> (self.active_running() == 0u64)
    {
        let finished = self
            .stats
            .tasks_completed
            .saturating_add(self.stats.tasks_failed)
            .saturating_add(self.stats.tasks_cancelled);
        self.active_running == 0u64 && finished == self.stats.tasks_submitted
    }

    /// Borrows the persistent `CostHistory` for checkpointing or inspection.
    pub fn cost_history(&self) -> (h: &CostHistory)
        ensures true
    {
        &self.history
    }
}

// ---- Barrier-Free Scheduling Laws -------------------------------------------------------------------

/// `WorkStealingScheduler` executes strictly zero global shard barriers.
#[simp]
pub law scheduler_zero_shard_barriers(st: SchedulerStats)
    ensures st.barrier_count() == 0u64
    by crush([SchedulerStats::barrier_count::ensures(&st)]);

/// A task with unfinished upstream dependencies (`remaining_deps > 0`) is never claimable.
#[simp]
pub law blocked_task_never_claimable(task: SchedTask)
    requires task.remaining_deps > 0u32
    ensures !task_is_claimable(&task)
    by crush([task_is_claimable]);

/// `task_priority_weight` is always at least the task's own estimated cost and critical-path cost.
#[simp]
pub law priority_weight_dominates_costs(task: SchedTask)
    ensures task_priority_weight(&task) >= task.estimated_cost_steps
        && task_priority_weight(&task) >= task.critical_path_steps
    by crush([task_priority_weight]);
