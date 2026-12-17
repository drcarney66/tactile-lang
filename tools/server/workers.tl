//! Persistent sandboxed plugin worker pool keyed by crate hash (`tools/server/workers.tl`).
//!
//! Implements:
//! - Runs userland `#[tactic]`, `Pass<A, B>`/`ProgPass`, `#[derive]`/`comptime`, and
//!   `#[lint]`/`#[metric]` plugins inside persistent child **worker processes** keyed by
//!   `(crate_hash, WorkerKind, abi_version)` so warm batched calls pay tens of microseconds rather
//!   than process-spawn overhead.
//! - Every worker process is ALWAYS launched inside a validated OS sandbox
//!   (`crate::sandbox::build_sandbox_profile` + `wrap_proc_spec_in_sandbox`) denying network
//!   access and denying all writes to `store`, checker binaries, `tcb/`, and active run dirs.
//! - A plugin trap (`TrapKind::Abort(STEP_BUDGET_TRAP_CODE)` or arithmetic trap) aborts only the
//!   disposable worker process and never the build server or editor; the pool
//!   transparently respawns a fresh sandboxed worker on the next request.
//! - **Deterministic failure vs wall watchdog separation:**
//!   - Deterministic failures (`BudgetExhausted`, `NoCertificate`, `SubgoalUnproved`,
//!     `TacticRefused`, `WorkerTrapped`) return `FailureOutcome::Deterministic(ProofFailureRecord)`
//!     and may enter the failure cache keyed by `(stmt, tactic_hash, budget)`.
//!   - Server wall-clock watchdog kills return `FailureOutcome::WallTimeoutNotCached` ("timeout
//!     (not cached)") and are strictly forbidden from entering the failure cache.

use crate::sandbox::{
    DEFAULT_WORKER_RLIMIT_AS_BYTES, DEFAULT_WORKER_RLIMIT_STACK_BYTES,
    DEFAULT_WORKER_WALL_TIMEOUT_MS, ProtectedPaths, SandboxErr, SandboxPlatform, SandboxProfile,
    SandboxRole, SandboxSpec, build_sandbox_profile, sandbox_protects_tcb, validate_sandbox_spec,
    wrap_proc_spec_in_sandbox,
};
use compiler::query::hir::Diag as QueryDiag;
use door::types::{DiagSeverity, Digest, TacFail};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Prop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{STEP_BUDGET_TRAP_CODE, Trace};
use std::hash::{Hash, Hasher};
use std::os::io::OsError;
use std::os::process::{Pid, SIG_ABRT, SIG_KILL};
use std::os::time::Duration;
use std::tools::proc::{ProcError, ProcSpec, ProcVerdict};
use store::failures::{
    FailureOutcome, TacticIdentity, compute_tactic_hash, is_cacheable_failure,
};
use store::schema::{FailureReason, ProofFailureKey, ProofFailureRecord};
use tactics_api::attrs::simp;

// ---- Pool Limits & Worker Identity ------------------------------------------------------------------

/// Default maximum persistent plugin worker processes held alive simultaneously (`16`).
pub const DEFAULT_MAX_PERSISTENT_WORKERS: usize = 16usize;

/// Default maximum batched calls served by one worker before graceful recycle (`4096`).
pub const DEFAULT_MAX_CALLS_BEFORE_RECYCLE: u64 = 4_096u64;

/// Default resident memory threshold (`1 GiB`) above which a plugin worker is recycled.
pub const DEFAULT_WORKER_RECYCLE_RSS_BYTES: u64 = 1_073_741_824u64;

/// Plugin worker wire-protocol ABI version (`1`).
pub const WORKER_PROTOCOL_ABI_VERSION: u32 = 1u32;

/// Kind of userland plugin hosted inside a persistent sandboxed worker.
pub enum WorkerKind {
    /// Userland `#[tactic] fn` worker (hosts `Tactics` static dispatch & optional Stage 2 `KernelView`).
    Tactic,
    /// Userland `Pass<A, B>` / `ProgPass` compiler transform worker.
    Pass,
    /// Item-comptime (`#[derive]`, `#[attribute(.., adds(..))]`, `comptime f(..);`) worker.
    DeriveComptime,
    /// Userland `#[lint]` and `#[metric]` policy runner over `tools::query::Queries` (which wraps
    /// `compiler::query::Queries` plus build-output views: objects, certs, receipts, leaves, tests).
    LintMetric,
}

impl WorkerKind {
    /// Canonical single-byte discriminant (`1..=4`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures 1u8 <= t && t <= 4u8
    {
        match self {
            WorkerKind::Tactic => 1u8,
            WorkerKind::Pass => 2u8,
            WorkerKind::DeriveComptime => 3u8,
            WorkerKind::LintMetric => 4u8,
        }
    }

    /// Maps `self` to its corresponding `crate::sandbox::SandboxRole`.
    pub open(pub) fn sandbox_role(self) -> (r: SandboxRole)
        ensures true
    {
        match self {
            WorkerKind::Tactic => SandboxRole::TacticWorker,
            WorkerKind::Pass => SandboxRole::PassWorker,
            WorkerKind::DeriveComptime => SandboxRole::DeriveComptimeWorker,
            WorkerKind::LintMetric => SandboxRole::LintMetricWorker,
        }
    }
}

impl Copy for WorkerKind {
    open(pub) fn copy(&self) -> (r: WorkerKind)
        ensures r == *self
    {
        match self {
            WorkerKind::Tactic => WorkerKind::Tactic,
            WorkerKind::Pass => WorkerKind::Pass,
            WorkerKind::DeriveComptime => WorkerKind::DeriveComptime,
            WorkerKind::LintMetric => WorkerKind::LintMetric,
        }
    }
}

impl Clone for WorkerKind {
    open(pub) fn clone(&self) -> (c: WorkerKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WorkerKind {
    open(pub) fn eq(&self, other: &WorkerKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([WorkerKind::eq, WorkerKind::tag]);
}

impl Ord for WorkerKind {
    open(pub) fn cmp(&self, other: &WorkerKind) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.copy().tag().cmp(&other.copy().tag())
    }
    law cmp_eq(a, b) by crush([WorkerKind::cmp, WorkerKind::tag]);
    law cmp_antisym(a, b) by crush([WorkerKind::cmp, WorkerKind::tag, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([WorkerKind::cmp, WorkerKind::tag]);
}

impl Hash for WorkerKind {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u8(self.copy().tag())
    }
}

/// Content-addressed pool key identifying one reusable plugin worker.
pub struct WorkerKey {
    /// BLAKE3 hash of the compiled plugin crate binary + dependency closure.
    pub crate_hash: Digest,
    /// Workload class (`Tactic`, `Pass`, `DeriveComptime`, `LintMetric`).
    pub kind: WorkerKind,
    /// Wire-protocol ABI version (prevents stale worker reuse across server upgrades).
    pub abi_version: u32,
}

impl Copy for WorkerKey {
    open(pub) fn copy(&self) -> (r: WorkerKey)
        ensures r == *self
    {
        WorkerKey {
            crate_hash: self.crate_hash.copy(),
            kind: self.kind,
            abi_version: self.abi_version,
        }
    }
}

impl Clone for WorkerKey {
    open(pub) fn clone(&self) -> (c: WorkerKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for WorkerKey {
    open(pub) fn eq(&self, other: &WorkerKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.crate_hash.eq(&other.crate_hash)
            && self.kind == other.kind
            && self.abi_version == other.abi_version
    }
    law eq_spec(a, b) by crush([WorkerKey::eq, Digest::eq_spec, WorkerKind::eq_spec]);
}

impl Hash for WorkerKey {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let s1 = self.crate_hash.hash(state);
        let s2 = self.kind.hash(s1);
        s2.write_u32(self.abi_version)
    }
}

/// Live handle to one sandboxed persistent worker process in `WorkerPool`.
pub struct WorkerHandle {
    /// Pool key `(crate_hash, kind, abi_version)`.
    pub key: WorkerKey,
    /// OS process identifier of the running sandboxed child.
    pub pid: Pid,
    /// Canonical BLAKE3 digest of the validated `SandboxProfile` confining this child.
    pub sandbox_profile_digest: Digest,
    /// Cumulative batched requests served by this process.
    pub calls_served: u64,
    /// Last sampled resident set size (RSS) in bytes.
    pub last_rss_bytes: u64,
    /// Whether the process is currently healthy and accepting framed IPC requests.
    pub alive: bool,
}

impl Copy for WorkerHandle {
    open(pub) fn copy(&self) -> (r: WorkerHandle)
        ensures r == *self
    {
        WorkerHandle {
            key: self.key,
            pid: self.pid,
            sandbox_profile_digest: self.sandbox_profile_digest.copy(),
            calls_served: self.calls_served,
            last_rss_bytes: self.last_rss_bytes,
            alive: self.alive,
        }
    }
}

impl Clone for WorkerHandle {
    open(pub) fn clone(&self) -> (c: WorkerHandle)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Batched Plugin Request / Outcome Types ---------------------------------------------------------

/// One proof goal inside a batched tactic worker request.
pub struct TacticBatchItem {
    /// Content-addressed statement hash of the goal.
    pub stmt_hash: Digest,
    /// Complete deterministic tactic identity (crate hash, path, env hash, rule sets, hints).
    pub tactic_id: TacticIdentity,
    /// Serialized `door::Goal` payload bytes.
    pub goal_bytes: Vec<u8>,
    /// Deterministic `Steps` + `KernelView::enter` step budget (never wall clock).
    pub step_budget: u64,
}

impl Drop for TacticBatchItem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TacticBatchItem { stmt_hash: _, tactic_id, goal_bytes, step_budget: _ } = self;
        let _ = (tactic_id, goal_bytes);
    }
}

/// Outcome for one goal inside a tactic batch.
pub enum TacticItemOutcome {
    /// Tactic produced a candidate proof term skeleton with `hole_count` remaining subgoals.
    CandidateFound {
        /// Content digest of the proof term skeleton.
        term_digest: Digest,
        /// Number of open subgoal holes (`0` for a closed proof).
        hole_count: usize,
        /// Deterministic steps spent (`<= step_budget`).
        steps_spent: u64,
    },
    /// Goal failed (either deterministic cacheable failure or uncached wall watchdog kill).
    Failed(FailureOutcome),
}

impl Drop for TacticItemOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TacticItemOutcome::CandidateFound { term_digest: _, hole_count: _, steps_spent: _ } => {}
            TacticItemOutcome::Failed(f) => {
                let _ = f;
            }
        }
    }
}

/// Batched compiler pass call dispatched to a sandboxed `WorkerKind::Pass` worker.
pub struct PassBatchItem {
    /// Source-dialect serialized `FunArena` bytes.
    pub input_arena_bytes: Vec<u8>,
    /// Pass item path listed in `tl.toml` `[pipeline]`.
    pub pass_path: String,
    /// Deterministic `Steps` budget for this pass invocation.
    pub step_budget: u64,
}

impl Drop for PassBatchItem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PassBatchItem { input_arena_bytes, pass_path, step_budget: _ } = self;
        let _ = (input_arena_bytes, pass_path);
    }
}

/// Outcome of one pass invocation inside a sandboxed pass worker.
pub enum PassItemOutcome {
    /// Pass succeeded, emitting serialized target `FunArena` bytes and optional `Witness` bytes.
    Ok {
        /// Target-dialect serialized `FunArena` bytes.
        output_arena_bytes: Vec<u8>,
        /// Optional serialized checker witness bytes.
        witness_bytes: Option<Vec<u8>>,
        /// Deterministic steps spent.
        steps_spent: u64,
    },
    /// Pass returned a deterministic error or trapped.
    Failed {
        /// Human-readable error summary.
        message: String,
        /// True iff the failure was a deterministic pass error (false for wall watchdog kills).
        deterministic: bool,
    },
}

impl Drop for PassItemOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            PassItemOutcome::Ok { output_arena_bytes, witness_bytes, steps_spent: _ } => {
                let _ = (output_arena_bytes, witness_bytes);
            }
            PassItemOutcome::Failed { message, deterministic: _ } => {
                let _ = message;
            }
        }
    }
}

/// Item-comptime (`#[derive]`, `#[attribute(.., adds(..))]`, `comptime f(..);`) request.
pub struct ComptimeCallReq {
    /// Expander item path.
    pub expander_path: String,
    /// Serialized `DeclInfo` / argument payload bytes.
    pub input_bytes: Vec<u8>,
    /// Serialized generic `#[dispatch_by(..)]` static handler tables collected by `compiler::expand::splice::collect_dispatch_specs`.
    pub dispatch_tables_bytes: Vec<u8>,
    /// Deterministic `Steps` budget for expansion.
    pub step_budget: u64,
}

impl Drop for ComptimeCallReq {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ComptimeCallReq { expander_path, input_bytes, dispatch_tables_bytes, step_budget: _ } = self;
        let _ = (expander_path, input_bytes, dispatch_tables_bytes);
    }
}

/// Outcome of one sandboxed item-comptime invocation.
pub enum ComptimeCallOutcome {
    /// Expansion succeeded and returned deterministic spliced item bytes plus dependency digests.
    Expanded {
        /// Serialized `Items` output spliced into the unit.
        emitted_items: Vec<u8>,
        /// Input/expander digests read during expansion.
        read_deps: Vec<Digest>,
        /// Deterministic steps spent.
        steps_spent: u64,
    },
    /// Expansion failed deterministically (`AttrErr` / `MetaErr`) or was killed by watchdog.
    Failed {
        /// Rendered diagnostic text.
        message: String,
        /// False when killed by wall watchdog (`"timeout (not cached)"`).
        deterministic: bool,
    },
}

impl Drop for ComptimeCallOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ComptimeCallOutcome::Expanded { emitted_items, read_deps, steps_spent: _ } => {
                let _ = (emitted_items, read_deps);
            }
            ComptimeCallOutcome::Failed { message, deterministic: _ } => {
                let _ = message;
            }
        }
    }
}

/// Request running userland `#[lint]` or `#[metric]` policy functions over `tools::query::Queries`.
pub struct PolicyCallReq {
    /// Canonical path of the `#[lint]` or `#[metric]` function.
    pub policy_fn_path: String,
    /// Serialized read-only `tools::query::Queries` view snapshot bytes (compiler + build-output views).
    pub queries_snapshot_bytes: Vec<u8>,
    /// Optional single `ItemId` for per-item cached lints (`Option::None` for unit-wide lints/metrics).
    pub item_id: Option<u32>,
    /// Deterministic `Steps` budget.
    pub step_budget: u64,
}

impl Drop for PolicyCallReq {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PolicyCallReq {
            policy_fn_path,
            queries_snapshot_bytes,
            item_id: _,
            step_budget: _,
        } = self;
        let _ = (policy_fn_path, queries_snapshot_bytes);
    }
}

/// Outcome of a sandboxed userland `#[lint]` or `#[metric]` invocation.
pub enum PolicyCallOutcome {
    /// `#[lint]` succeeded and returned zero or more `compiler::query::hir::Diag` records.
    LintDiags {
        /// Diagnostics produced by the userland lint.
        diags: Vec<QueryDiag>,
        /// Deterministic steps spent.
        steps_spent: u64,
    },
    /// `#[metric]` succeeded and returned its `u64` ratchet measurement.
    MetricValue {
        /// Measured non-diagnostic ratchet value.
        value: u64,
        /// Deterministic steps spent.
        steps_spent: u64,
    },
    /// Policy worker failed or hit wall watchdog timeout.
    Failed {
        /// Failure summary.
        message: String,
        /// False for wall-clock watchdog kills.
        deterministic: bool,
    },
}

impl Drop for PolicyCallOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            PolicyCallOutcome::LintDiags { diags, steps_spent: _ } => {
                let _ = diags;
            }
            PolicyCallOutcome::MetricValue { value: _, steps_spent: _ } => {}
            PolicyCallOutcome::Failed { message, deterministic: _ } => {
                let _ = message;
            }
        }
    }
}

// ---- Worker OS Capability, Errors, Configuration & Pool ---------------------------------------------

/// Raw result of one framed RPC round-trip to a live sandboxed worker process.
pub struct WorkerRpcRaw {
    /// Framed response bytes when the worker replied cleanly.
    pub response_bytes: Vec<u8>,
    /// True iff the server wall-clock watchdog killed the worker during this call.
    pub watchdog_killed: bool,
    /// True iff the worker exited via a deterministic `Steps` budget trap (`STEP_BUDGET_TRAP_CODE`).
    pub trapped_step_budget: bool,
    /// Optional termination verdict if the worker died mid-request.
    pub death_verdict: Option<ProcVerdict>,
    /// Observed wall-clock duration in milliseconds.
    pub wall_elapsed_ms: u64,
    /// Sampled resident set size in bytes after the call.
    pub rss_bytes: u64,
}

impl Drop for WorkerRpcRaw {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WorkerRpcRaw {
            response_bytes,
            watchdog_killed: _,
            trapped_step_budget: _,
            death_verdict: _,
            wall_elapsed_ms: _,
            rss_bytes: _,
        } = self;
        let _ = response_bytes;
    }
}

/// Errors returned by `WorkerPool` management and sandbox setup.
pub enum WorkerPoolErr {
    /// `SandboxSpec` failed validation before any process was spawned.
    SandboxRejected(SandboxErr),
    /// Spawning the sandboxed worker process failed.
    SpawnFailed(ProcError),
    /// Low-level OS pipe or signal error.
    Os(OsError),
    /// Worker returned malformed or truncated wire framing.
    ProtocolCorrupt,
    /// Worker binary path for `key` was not registered in the pool.
    UnknownWorkerBinary(WorkerKey),
}

/// Host capability isolating persistent sandboxed worker lifecycle and framed IPC.
pub effect WorkerOs {
    /// Spawns a persistent sandboxed worker using the already-wrapped `ProcSpec`, returning its `Pid`.
    fn spawn_persistent(spec: &ProcSpec) -> Result<Pid, ProcError>;

    /// Sends one framed request payload to `pid` under a hard wall-clock `watchdog` cap.
    fn rpc_call(
        pid: Pid,
        request_bytes: &[u8],
        watchdog: Duration,
    ) -> Result<WorkerRpcRaw, OsError>;

    /// Terminates and reaps persistent worker `pid`.
    fn kill_and_reap(pid: Pid) -> Result<(), OsError>;
}

/// Configuration for `WorkerPool`.
pub struct WorkerPoolConfig {
    /// Host OS sandbox mechanism (`MacosSandboxExec` or `LinuxNamespacesSeccomp`).
    pub platform: SandboxPlatform,
    /// Protected TCB, store, checker, and run directories denied all writes.
    pub protected: ProtectedPaths,
    /// Maximum persistent workers kept alive concurrently (`>= 1`).
    pub max_workers: usize,
    /// Recycle a worker after serving this many batched requests (`>= 1`).
    pub max_calls_before_recycle: u64,
    /// Recycle a worker when its RSS exceeds this byte ceiling (`>= 1`).
    pub recycle_rss_bytes: u64,
    /// Per-call server wall-clock watchdog limit (`> 0 ms`, kills reported as uncached timeout).
    pub wall_watchdog_ms: u64,
    /// Virtual address-space limit (`RLIMIT_AS`) applied to every worker.
    pub rlimit_as_bytes: u64,
    /// Stack limit (`RLIMIT_STACK`) applied to every worker.
    pub rlimit_stack_bytes: u64,
}

impl Drop for WorkerPoolConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WorkerPoolConfig {
            platform: _,
            protected,
            max_workers: _,
            max_calls_before_recycle: _,
            recycle_rss_bytes: _,
            wall_watchdog_ms: _,
            rlimit_as_bytes: _,
            rlimit_stack_bytes: _,
        } = self;
        let _ = protected;
    }
}

/// Classifies a failed tactic worker call into `store::failures::FailureOutcome`, strictly
/// guaranteeing that server wall-clock watchdog kills produce `FailureOutcome::WallTimeoutNotCached`
/// and NEVER enter the deterministic proof-failure cache.
pub fn classify_tactic_worker_failure(
    stmt_hash: Digest,
    tactic_hash: Digest,
    budget_steps: u64,
    steps_spent: u64,
    raw: &WorkerRpcRaw,
    deterministic_reason: Option<FailureReason>,
    summary: String,
) -> (outcome: FailureOutcome) with Alloc
    ensures raw.watchdog_killed ==> !is_cacheable_failure(&outcome)
    ensures raw.watchdog_killed ==> match outcome {
        FailureOutcome::WallTimeoutNotCached { wall_elapsed_ms, .. } => {
            wall_elapsed_ms == raw.wall_elapsed_ms
        }
        FailureOutcome::Deterministic(_) => false,
    }
{
    if raw.watchdog_killed {
        let _ = summary;
        return FailureOutcome::WallTimeoutNotCached {
            stmt_hash,
            tactic_hash,
            wall_elapsed_ms: raw.wall_elapsed_ms,
        };
    }
    let reason = if raw.trapped_step_budget {
        FailureReason::BudgetExhausted
    } else {
        match deterministic_reason {
            Option::Some(r) => r,
            Option::None => FailureReason::WorkerTrapped,
        }
    };
    let clamped_spent = if steps_spent <= budget_steps {
        steps_spent
    } else {
        budget_steps
    };
    let _ = (STEP_BUDGET_TRAP_CODE, SIG_ABRT, SIG_KILL, TacFail::Budget);
    FailureOutcome::Deterministic(ProofFailureRecord {
        key: ProofFailureKey {
            stmt_hash,
            tactic_hash,
            budget_steps,
        },
        reason,
        steps_spent: clamped_spent,
        summary,
        failed_subgoal_stmt: Option::None,
    })
}

/// Returns `true` iff persistent worker `h` should be recycled due to call count, RSS ceiling,
/// or loss of liveness.
pub open(pub) fn worker_needs_recycle(
    h: &WorkerHandle,
    max_calls: u64,
    max_rss_bytes: u64,
) -> (recycle: bool)
    ensures !h.alive ==> recycle
    ensures (h.calls_served >= max_calls || h.last_rss_bytes > max_rss_bytes) ==> recycle
{
    !h.alive || h.calls_served >= max_calls || h.last_rss_bytes > max_rss_bytes
}

/// Persistent sandboxed plugin worker pool keyed by `WorkerKey`.
pub struct WorkerPool {
    cfg: WorkerPoolConfig,
    live: HashMap<WorkerKey, WorkerHandle>,
    binary_paths: HashMap<WorkerKey, String>,
    total_spawns: u64,
    total_watchdog_kills: u64,
    total_recycles: u64,
}

impl Drop for WorkerPool {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WorkerPool {
            cfg,
            live,
            binary_paths,
            total_spawns: _,
            total_watchdog_kills: _,
            total_recycles: _,
        } = self;
        let _ = (cfg, live, binary_paths);
    }
}

// ---- Little-endian worker wire-framing helpers ------------------------------------------------------

fn push_u32_le(buf: &mut Vec<u8>, v: u32) with Alloc {
    buf.push(u8::truncate(v));
    buf.push(u8::truncate(v >> 8u32));
    buf.push(u8::truncate(v >> 16u32));
    buf.push(u8::truncate(v >> 24u32));
}

fn push_u64_le(buf: &mut Vec<u8>, v: u64) with Alloc {
    for k in 0u32..8u32 {
        buf.push(u8::truncate(v >> (k * 8u32)));
    }
}

fn push_len_bytes(buf: &mut Vec<u8>, data: &[u8]) with Alloc {
    push_u32_le(buf, u32::truncate(data.len()));
    buf.extend_from_slice(data);
}

fn read_u32_le(buf: &[u8], pos: &mut usize) -> Option<u32> {
    if *pos + 4usize > buf.len() {
        return Option::None;
    }
    let p = *pos;
    let v: u32 = (buf[p] as u32)
        | ((buf[p + 1usize] as u32) << 8u32)
        | ((buf[p + 2usize] as u32) << 16u32)
        | ((buf[p + 3usize] as u32) << 24u32);
    *pos = p + 4usize;
    Option::Some(v)
}

fn read_u64_le(buf: &[u8], pos: &mut usize) -> Option<u64> {
    if *pos + 8usize > buf.len() {
        return Option::None;
    }
    let p = *pos;
    let mut v: u64 = 0u64;
    for k in 0usize..8usize {
        v = v | ((buf[p + k] as u64) << (u32::truncate(k) * 8u32));
    }
    *pos = p + 8usize;
    Option::Some(v)
}

fn read_digest(buf: &[u8], pos: &mut usize) -> Option<Digest> {
    if *pos + 32usize > buf.len() {
        return Option::None;
    }
    let p = *pos;
    let mut bytes: [u8; 32] = [0u8; 32];
    for k in 0usize..32usize {
        bytes[k] = buf[p + k];
    }
    *pos = p + 32usize;
    Option::Some(Digest { bytes })
}

fn read_len_bytes(buf: &[u8], pos: &mut usize) -> Option<Vec<u8>> with Alloc {
    let len = read_u32_le(buf, pos)? as usize;
    if *pos + len > buf.len() {
        return Option::None;
    }
    let p = *pos;
    let mut out = Vec::<u8>::with_capacity(len);
    out.extend_from_slice(&buf[p..p + len]);
    *pos = p + len;
    Option::Some(out)
}

fn read_len_string(buf: &[u8], pos: &mut usize) -> Option<String> with Alloc {
    let bs = read_len_bytes(buf, pos)?;
    match String::from_utf8(bs) {
        Result::Ok(s) => Option::Some(s),
        Result::Err(_) => Option::None,
    }
}

fn clone_protected_paths(src: &ProtectedPaths) -> ProtectedPaths with Alloc {
    let mut dirs = Vec::<String>::with_capacity(src.checker_bin_dirs.len());
    for i in 0usize..src.checker_bin_dirs.len() {
        dirs.push(src.checker_bin_dirs[i].clone());
    }
    ProtectedPaths {
        store_root: src.store_root.clone(),
        checker_bin_dirs: dirs,
        tcb_root: src.tcb_root.clone(),
        run_dir: src.run_dir.clone(),
        nix_store_root: src.nix_store_root.clone(),
    }
}

fn decode_failure_reason(tag: u8) -> FailureReason {
    match tag {
        0u8 => FailureReason::BudgetExhausted,
        1u8 => FailureReason::NoCertificate,
        2u8 => FailureReason::SubgoalUnproved,
        3u8 => FailureReason::TacticRefused,
        _ => FailureReason::WorkerTrapped,
    }
}

fn decode_diag_severity(tag: u8) -> DiagSeverity {
    match tag {
        0u8 => DiagSeverity::Error,
        1u8 => DiagSeverity::Warning,
        2u8 => DiagSeverity::Note,
        _ => DiagSeverity::Help,
    }
}

impl WorkerPool {
    /// Creates an empty `WorkerPool` governed by `cfg`.
    pub fn new(cfg: WorkerPoolConfig) -> (pool: WorkerPool)
        ensures pool.live_count() == 0usize
            && pool.total_watchdog_kills() == 0u64
    {
        let _ = (
            DEFAULT_WORKER_RLIMIT_AS_BYTES,
            DEFAULT_WORKER_RLIMIT_STACK_BYTES,
            DEFAULT_WORKER_WALL_TIMEOUT_MS,
            DEFAULT_MAX_PERSISTENT_WORKERS,
            DEFAULT_MAX_CALLS_BEFORE_RECYCLE,
            DEFAULT_WORKER_RECYCLE_RSS_BYTES,
            WORKER_PROTOCOL_ABI_VERSION,
        );
        WorkerPool {
            cfg,
            live: HashMap::new(),
            binary_paths: HashMap::new(),
            total_spawns: 0u64,
            total_watchdog_kills: 0u64,
            total_recycles: 0u64,
        }
    }

    /// Number of currently live persistent sandboxed worker processes.
    pub fn live_count(&self) -> (n: usize)
        ensures true
    {
        self.live.len()
    }

    /// Cumulative wall-clock watchdog kills observed across all plugin calls.
    pub fn total_watchdog_kills(&self) -> (n: u64)
        ensures true
    {
        self.total_watchdog_kills
    }

    /// Registers the compiled worker executable path for `key`.
    pub fn register_worker_binary(&mut self, key: WorkerKey, binary_path: &str) with Alloc
        ensures true
    {
        let _ = self.binary_paths.insert(key, String::from_str(binary_path));
    }

    /// Evicts and reaps a live worker for `key` if present.
    fn evict_worker(&mut self, key: &WorkerKey) with WorkerOs + Alloc {
        if let Option::Some(h) = self.live.remove(key) {
            let _ = WorkerOs::kill_and_reap(h.pid);
        }
    }

    /// Records a completed RPC call's counter and RSS sample on the live handle for `key`.
    fn record_worker_call(&mut self, key: &WorkerKey, rss_bytes: u64) {
        let _ = self.live.update(key, |h: &mut WorkerHandle| {
            h.calls_served = h.calls_served.saturating_add(1u64);
            h.last_rss_bytes = rss_bytes;
        });
    }

    /// Acquires a healthy persistent sandboxed worker for `key`, or validates a fresh
    /// `SandboxProfile` and spawns a new confined worker process on miss/recycle.
    pub fn acquire_or_spawn(
        &mut self,
        key: WorkerKey,
        read_only_inputs: &[String],
        scratch_dir: Option<&str>,
    ) -> (r: Result<WorkerHandle, WorkerPoolErr>) with WorkerOs + Trace + Alloc + div
        ensures match r {
            Result::Ok(h) => h.key == key && h.alive,
            Result::Err(_) => true,
        }
    {
        if let Option::Some(existing_ref) = self.live.get(&key) {
            let existing = existing_ref.copy();
            if !worker_needs_recycle(
                &existing,
                self.cfg.max_calls_before_recycle,
                self.cfg.recycle_rss_bytes,
            ) {
                return Result::Ok(existing);
            }
            let _ = self.live.remove(&key);
            let _ = WorkerOs::kill_and_reap(existing.pid);
            self.total_recycles = self.total_recycles.saturating_add(1u64);
        }

        // Enforce `max_workers` cap by recycling the busiest live worker before spawning a new one.
        if self.cfg.max_workers > 0usize && self.live.len() >= self.cfg.max_workers {
            let mut victim_key: Option<WorkerKey> = Option::None;
            let mut victim_calls: u64 = 0u64;
            self.live.for_each(|k: &WorkerKey, h: &WorkerHandle| {
                let take = match victim_key {
                    Option::None => true,
                    Option::Some(_) => h.calls_served >= victim_calls,
                };
                if take {
                    victim_key = Option::Some(k.copy());
                    victim_calls = h.calls_served;
                }
            });
            if let Option::Some(vk) = victim_key {
                self.evict_worker(&vk);
                self.total_recycles = self.total_recycles.saturating_add(1u64);
            }
        }

        let bin_path = match self.binary_paths.get(&key) {
            Option::Some(p) => p.clone(),
            Option::None => return Result::Err(WorkerPoolErr::UnknownWorkerBinary(key)),
        };

        let mut ro_paths = Vec::<String>::with_capacity(read_only_inputs.len() + 1usize);
        ro_paths.push(bin_path.clone());
        for i in 0usize..read_only_inputs.len() {
            ro_paths.push(read_only_inputs[i].clone());
        }
        let scratch = match scratch_dir {
            Option::Some(s) => Option::Some(String::from_str(s)),
            Option::None => Option::None,
        };
        let spec = SandboxSpec {
            platform: self.cfg.platform,
            role: key.kind.sandbox_role(),
            read_only_paths: ro_paths,
            scratch_dir: scratch,
            protected: clone_protected_paths(&self.cfg.protected),
            allow_network: false,
            deny_protected_writes: true,
            rlimit_as_bytes: self.cfg.rlimit_as_bytes,
            rlimit_stack_bytes: self.cfg.rlimit_stack_bytes,
            wall_timeout_ms: self.cfg.wall_watchdog_ms,
        };
        if let Result::Err(e) = validate_sandbox_spec(&spec) {
            return Result::Err(WorkerPoolErr::SandboxRejected(e));
        }
        let profile = match build_sandbox_profile(&spec) {
            Result::Ok(p) => p,
            Result::Err(e) => return Result::Err(WorkerPoolErr::SandboxRejected(e)),
        };

        let mut inner = ProcSpec::new(bin_path.as_str());
        inner.push_arg("--worker-serve");
        inner.push_arg(key.kind.sandbox_role().as_str());
        let wrapped = wrap_proc_spec_in_sandbox(&profile, &inner);

        let pid = match WorkerOs::spawn_persistent(&wrapped) {
            Result::Ok(p) => p,
            Result::Err(e) => return Result::Err(WorkerPoolErr::SpawnFailed(e)),
        };
        let hdl = WorkerHandle {
            key,
            pid,
            sandbox_profile_digest: profile.profile_digest.copy(),
            calls_served: 0u64,
            last_rss_bytes: 0u64,
            alive: true,
        };
        let _ = self.live.insert(key, hdl.copy());
        self.total_spawns = self.total_spawns.saturating_add(1u64);
        Trace::label("workers:spawn_sandboxed");
        Result::Ok(hdl)
    }

    /// Executes a batch of proof goals on the persistent sandboxed tactic worker for `key`.
    ///
    /// Every wall-clock watchdog kill kills and evicts the hung worker and reports
    /// `FailureOutcome::WallTimeoutNotCached` ("timeout (not cached)").
    pub fn run_tactic_batch(
        &mut self,
        key: WorkerKey,
        items: &[TacticBatchItem],
    ) -> (r: Result<Vec<TacticItemOutcome>, WorkerPoolErr>) with WorkerOs + Trace + Alloc + div
        requires key.kind == WorkerKind::Tactic
        ensures match r {
            Result::Ok(outs) => outs.len() == items.len(),
            Result::Err(_) => true,
        }
    {
        let mut outs = Vec::<TacticItemOutcome>::with_capacity(items.len());
        let watchdog = Duration::from_millis(self.cfg.wall_watchdog_ms);

        for i in 0usize..items.len()
            invariant outs.len() == i
        {
            let hdl = self.acquire_or_spawn(key, &[], Option::None)?;
            let item = &items[i];
            let tactic_hash = compute_tactic_hash(&item.tactic_id);

            let mut req_buf = Vec::<u8>::with_capacity(81usize + item.goal_bytes.len());
            req_buf.push(WorkerKind::Tactic.tag());
            push_u32_le(&mut req_buf, key.abi_version);
            req_buf.extend_from_slice(item.stmt_hash.as_bytes().as_slice());
            req_buf.extend_from_slice(tactic_hash.as_bytes().as_slice());
            push_u64_le(&mut req_buf, item.step_budget);
            push_len_bytes(&mut req_buf, item.goal_bytes.as_slice());

            let raw = match WorkerOs::rpc_call(hdl.pid, req_buf.as_slice(), watchdog) {
                Result::Ok(r) => r,
                Result::Err(e) => {
                    self.evict_worker(&key);
                    return Result::Err(WorkerPoolErr::Os(e));
                }
            };

            if raw.watchdog_killed {
                self.total_watchdog_kills = self.total_watchdog_kills.saturating_add(1u64);
                self.evict_worker(&key);
                let outcome = classify_tactic_worker_failure(
                    item.stmt_hash.copy(),
                    tactic_hash,
                    item.step_budget,
                    item.step_budget,
                    &raw,
                    Option::None,
                    String::from_str("timeout (not cached)"),
                );
                outs.push(TacticItemOutcome::Failed(outcome));
                continue;
            }

            if raw.trapped_step_budget || raw.death_verdict.is_some() {
                self.evict_worker(&key);
                let reason = if raw.trapped_step_budget {
                    FailureReason::BudgetExhausted
                } else {
                    FailureReason::WorkerTrapped
                };
                let outcome = classify_tactic_worker_failure(
                    item.stmt_hash.copy(),
                    tactic_hash,
                    item.step_budget,
                    item.step_budget,
                    &raw,
                    Option::Some(reason),
                    String::from_str("tactic worker trapped"),
                );
                outs.push(TacticItemOutcome::Failed(outcome));
                continue;
            }

            self.record_worker_call(&key, raw.rss_bytes);
            let resp = raw.response_bytes.as_slice();
            if resp.is_empty() {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            }
            let mut pos: usize = 1usize;
            if resp[0usize] == 0u8 {
                let Option::Some(term_digest) = read_digest(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                let Option::Some(hole_count_u64) = read_u64_le(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                let Option::Some(steps_raw) = read_u64_le(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                let steps_spent = if steps_raw <= item.step_budget {
                    steps_raw
                } else {
                    item.step_budget
                };
                outs.push(TacticItemOutcome::CandidateFound {
                    term_digest,
                    hole_count: usize::truncate(hole_count_u64),
                    steps_spent,
                });
            } else if resp[0usize] == 1u8 {
                if pos >= resp.len() {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                }
                let reason = decode_failure_reason(resp[pos]);
                pos += 1usize;
                let Option::Some(steps_spent) = read_u64_le(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                let Option::Some(summary) = read_len_string(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                let outcome = classify_tactic_worker_failure(
                    item.stmt_hash.copy(),
                    tactic_hash,
                    item.step_budget,
                    steps_spent,
                    &raw,
                    Option::Some(reason),
                    summary,
                );
                outs.push(TacticItemOutcome::Failed(outcome));
            } else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            }
        }
        Trace::label("workers:tactic_batch_complete");
        Result::Ok(outs)
    }

    /// Executes a batch of compiler passes on the persistent sandboxed pass worker for `key`.
    pub fn run_pass_batch(
        &mut self,
        key: WorkerKey,
        items: &[PassBatchItem],
    ) -> (r: Result<Vec<PassItemOutcome>, WorkerPoolErr>) with WorkerOs + Trace + Alloc + div
        requires key.kind == WorkerKind::Pass
        ensures match r {
            Result::Ok(outs) => outs.len() == items.len(),
            Result::Err(_) => true,
        }
    {
        let mut outs = Vec::<PassItemOutcome>::with_capacity(items.len());
        let watchdog = Duration::from_millis(self.cfg.wall_watchdog_ms);

        for i in 0usize..items.len()
            invariant outs.len() == i
        {
            let hdl = self.acquire_or_spawn(key, &[], Option::None)?;
            let item = &items[i];

            let mut req_buf = Vec::<u8>::with_capacity(
                21usize + item.pass_path.len() + item.input_arena_bytes.len(),
            );
            req_buf.push(WorkerKind::Pass.tag());
            push_u32_le(&mut req_buf, key.abi_version);
            push_u64_le(&mut req_buf, item.step_budget);
            push_len_bytes(&mut req_buf, item.pass_path.as_bytes());
            push_len_bytes(&mut req_buf, item.input_arena_bytes.as_slice());

            let raw = match WorkerOs::rpc_call(hdl.pid, req_buf.as_slice(), watchdog) {
                Result::Ok(r) => r,
                Result::Err(e) => {
                    self.evict_worker(&key);
                    return Result::Err(WorkerPoolErr::Os(e));
                }
            };

            if raw.watchdog_killed {
                self.total_watchdog_kills = self.total_watchdog_kills.saturating_add(1u64);
                self.evict_worker(&key);
                outs.push(PassItemOutcome::Failed {
                    message: String::from_str("timeout (not cached)"),
                    deterministic: false,
                });
                continue;
            }
            if raw.trapped_step_budget || raw.death_verdict.is_some() {
                self.evict_worker(&key);
                outs.push(PassItemOutcome::Failed {
                    message: String::from_str("pass worker trapped"),
                    deterministic: true,
                });
                continue;
            }

            self.record_worker_call(&key, raw.rss_bytes);
            let resp = raw.response_bytes.as_slice();
            if resp.is_empty() {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            }
            let mut pos: usize = 1usize;
            if resp[0usize] == 0u8 {
                let Option::Some(steps_spent) = read_u64_le(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                let Option::Some(output_arena_bytes) = read_len_bytes(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                if pos >= resp.len() {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                }
                let has_wit = resp[pos] != 0u8;
                pos += 1usize;
                let witness_bytes = if has_wit {
                    let Option::Some(wb) = read_len_bytes(resp, &mut pos) else {
                        return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                    };
                    Option::Some(wb)
                } else {
                    Option::None
                };
                outs.push(PassItemOutcome::Ok {
                    output_arena_bytes,
                    witness_bytes,
                    steps_spent,
                });
            } else if resp[0usize] == 1u8 {
                let Option::Some(message) = read_len_string(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                outs.push(PassItemOutcome::Failed {
                    message,
                    deterministic: true,
                });
            } else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            }
        }
        Trace::label("workers:pass_batch_complete");
        Result::Ok(outs)
    }

    /// Executes one item-comptime (`#[derive]`, attribute expander, or `comptime f(..);`) call
    /// inside a sandboxed `DeriveComptime` worker.
    pub fn run_comptime_call(
        &mut self,
        key: WorkerKey,
        req: &ComptimeCallReq,
    ) -> (r: Result<ComptimeCallOutcome, WorkerPoolErr>) with WorkerOs + Trace + Alloc + div
        requires key.kind == WorkerKind::DeriveComptime
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let hdl = self.acquire_or_spawn(key, &[], Option::None)?;
        let watchdog = Duration::from_millis(self.cfg.wall_watchdog_ms);

        let mut req_buf = Vec::<u8>::with_capacity(
            25usize + req.expander_path.len() + req.input_bytes.len() + req.dispatch_tables_bytes.len(),
        );
        req_buf.push(WorkerKind::DeriveComptime.tag());
        push_u32_le(&mut req_buf, key.abi_version);
        push_u64_le(&mut req_buf, req.step_budget);
        push_len_bytes(&mut req_buf, req.expander_path.as_bytes());
        push_len_bytes(&mut req_buf, req.input_bytes.as_slice());
        push_len_bytes(&mut req_buf, req.dispatch_tables_bytes.as_slice());

        let raw = match WorkerOs::rpc_call(hdl.pid, req_buf.as_slice(), watchdog) {
            Result::Ok(r) => r,
            Result::Err(e) => {
                self.evict_worker(&key);
                return Result::Err(WorkerPoolErr::Os(e));
            }
        };

        if raw.watchdog_killed {
            self.total_watchdog_kills = self.total_watchdog_kills.saturating_add(1u64);
            self.evict_worker(&key);
            return Result::Ok(ComptimeCallOutcome::Failed {
                message: String::from_str("timeout (not cached)"),
                deterministic: false,
            });
        }
        if raw.trapped_step_budget || raw.death_verdict.is_some() {
            self.evict_worker(&key);
            return Result::Ok(ComptimeCallOutcome::Failed {
                message: String::from_str("comptime worker trapped"),
                deterministic: true,
            });
        }

        self.record_worker_call(&key, raw.rss_bytes);
        let resp = raw.response_bytes.as_slice();
        if resp.is_empty() {
            return Result::Err(WorkerPoolErr::ProtocolCorrupt);
        }
        let mut pos: usize = 1usize;
        if resp[0usize] == 0u8 {
            let Option::Some(steps_spent) = read_u64_le(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            let Option::Some(emitted_items) = read_len_bytes(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            let Option::Some(dep_count_u32) = read_u32_le(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            let dep_count = dep_count_u32 as usize;
            let mut read_deps = Vec::<Digest>::with_capacity(dep_count);
            for _ in 0usize..dep_count {
                let Option::Some(d) = read_digest(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                read_deps.push(d);
            }
            Trace::label("workers:comptime_expanded");
            Result::Ok(ComptimeCallOutcome::Expanded {
                emitted_items,
                read_deps,
                steps_spent,
            })
        } else if resp[0usize] == 1u8 {
            let Option::Some(message) = read_len_string(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            Result::Ok(ComptimeCallOutcome::Failed {
                message,
                deterministic: true,
            })
        } else {
            Result::Err(WorkerPoolErr::ProtocolCorrupt)
        }
    }

    /// Executes one userland `#[lint]` or `#[metric]` policy function inside a sandboxed
    /// `LintMetric` worker.
    pub fn run_policy_call(
        &mut self,
        key: WorkerKey,
        req: &PolicyCallReq,
    ) -> (r: Result<PolicyCallOutcome, WorkerPoolErr>) with WorkerOs + Trace + Alloc + div
        requires key.kind == WorkerKind::LintMetric
        ensures match r {
            Result::Ok(_) | Result::Err(_) => true,
        }
    {
        let hdl = self.acquire_or_spawn(key, &[], Option::None)?;
        let watchdog = Duration::from_millis(self.cfg.wall_watchdog_ms);

        let mut req_buf = Vec::<u8>::with_capacity(
            26usize + req.policy_fn_path.len() + req.queries_snapshot_bytes.len(),
        );
        req_buf.push(WorkerKind::LintMetric.tag());
        push_u32_le(&mut req_buf, key.abi_version);
        push_u64_le(&mut req_buf, req.step_budget);
        match req.item_id {
            Option::Some(id) => {
                req_buf.push(1u8);
                push_u32_le(&mut req_buf, id);
            }
            Option::None => {
                req_buf.push(0u8);
                push_u32_le(&mut req_buf, 0u32);
            }
        }
        push_len_bytes(&mut req_buf, req.policy_fn_path.as_bytes());
        push_len_bytes(&mut req_buf, req.queries_snapshot_bytes.as_slice());

        let raw = match WorkerOs::rpc_call(hdl.pid, req_buf.as_slice(), watchdog) {
            Result::Ok(r) => r,
            Result::Err(e) => {
                self.evict_worker(&key);
                return Result::Err(WorkerPoolErr::Os(e));
            }
        };

        if raw.watchdog_killed {
            self.total_watchdog_kills = self.total_watchdog_kills.saturating_add(1u64);
            self.evict_worker(&key);
            return Result::Ok(PolicyCallOutcome::Failed {
                message: String::from_str("timeout (not cached)"),
                deterministic: false,
            });
        }
        if raw.trapped_step_budget || raw.death_verdict.is_some() {
            self.evict_worker(&key);
            return Result::Ok(PolicyCallOutcome::Failed {
                message: String::from_str("policy worker trapped"),
                deterministic: true,
            });
        }

        self.record_worker_call(&key, raw.rss_bytes);
        let resp = raw.response_bytes.as_slice();
        if resp.is_empty() {
            return Result::Err(WorkerPoolErr::ProtocolCorrupt);
        }
        let mut pos: usize = 1usize;
        if resp[0usize] == 0u8 {
            let Option::Some(steps_spent) = read_u64_le(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            let Option::Some(diag_count_u32) = read_u32_le(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            let diag_count = diag_count_u32 as usize;
            let mut diags = Vec::<QueryDiag>::with_capacity(diag_count);
            for _ in 0usize..diag_count {
                let Option::Some(code) = read_len_string(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                if pos >= resp.len() {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                }
                let severity = decode_diag_severity(resp[pos]);
                pos += 1usize;
                let Option::Some(message) = read_len_string(resp, &mut pos) else {
                    return Result::Err(WorkerPoolErr::ProtocolCorrupt);
                };
                diags.push(QueryDiag {
                    code,
                    severity,
                    message,
                    span: Option::None,
                    item: Option::None,
                    obligation: Option::None,
                    notes: Vec::new(),
                    help: Option::None,
                });
            }
            Trace::label("workers:policy_lint_complete");
            Result::Ok(PolicyCallOutcome::LintDiags { diags, steps_spent })
        } else if resp[0usize] == 1u8 {
            let Option::Some(steps_spent) = read_u64_le(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            let Option::Some(value) = read_u64_le(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            Trace::label("workers:policy_metric_complete");
            Result::Ok(PolicyCallOutcome::MetricValue { value, steps_spent })
        } else if resp[0usize] == 2u8 {
            let Option::Some(message) = read_len_string(resp, &mut pos) else {
                return Result::Err(WorkerPoolErr::ProtocolCorrupt);
            };
            Result::Ok(PolicyCallOutcome::Failed {
                message,
                deterministic: true,
            })
        } else {
            Result::Err(WorkerPoolErr::ProtocolCorrupt)
        }
    }

    /// Terminates and reaps all live persistent worker processes cleanly on server shutdown.
    pub fn shutdown_all(&mut self) -> (reaped: usize) with WorkerOs + Trace + Alloc
        ensures self.live_count() == 0usize
    {
        let mut pids = Vec::<Pid>::with_capacity(self.live.len());
        self.live.for_each(|_k: &WorkerKey, h: &WorkerHandle| -> () with Alloc {
            pids.push(h.pid);
        });
        self.live.clear();
        let mut reaped: usize = 0usize;
        for i in 0usize..pids.len() {
            if let Result::Ok(()) = WorkerOs::kill_and_reap(pids[i]) {
                reaped += 1usize;
            }
        }
        Trace::label("workers:shutdown_all");
        reaped
    }
}

// ---- Sandbox & Watchdog Cacheability Laws -----------------------------------------------------------

/// A server wall-clock watchdog kill is NEVER cacheable in the deterministic proof-failure cache
/// (reported as `"timeout (not cached)"`).
#[simp]
pub law watchdog_kill_never_cached(
    stmt_hash: Digest,
    tactic_hash: Digest,
    budget_steps: u64,
    steps_spent: u64,
    raw: WorkerRpcRaw,
    reason: Option<FailureReason>,
    summary: String,
) with Alloc
    requires raw.watchdog_killed
    ensures !is_cacheable_failure(&classify_tactic_worker_failure(
        stmt_hash,
        tactic_hash,
        budget_steps,
        steps_spent,
        &raw,
        reason,
        summary,
    ))
    by crush([classify_tactic_worker_failure::ensures(
        stmt_hash,
        tactic_hash,
        budget_steps,
        steps_spent,
        &raw,
        reason,
        summary,
    )]);

/// A worker that is no longer alive always triggers recycling before reuse.
#[simp]
pub law dead_worker_always_recycled(h: WorkerHandle, max_calls: u64, max_rss: u64)
    requires !h.alive
    ensures worker_needs_recycle(&h, max_calls, max_rss)
    by crush([worker_needs_recycle]);

/// Building a `SandboxProfile` for a worker succeeds ONLY when `sandbox_protects_tcb` holds.
pub law worker_sandbox_profile_requires_tcb_protection(spec: SandboxSpec, prof: SandboxProfile) with Alloc
    requires build_sandbox_profile(&spec) == Result::Ok(prof)
    ensures sandbox_protects_tcb(&spec)
    by crush([build_sandbox_profile::ensures(&spec)]);
