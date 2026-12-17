//! Optional resident prefix-scope `lean-gen serve` driver (`tools/server/checker_serve.tl`).:
//!
//! - Optional edit-loop acceleration only (enabled only if fresh processes miss the
//!   interactive edit latency target).
//! - Keeps ONE counted workspace image loaded in an external supervised child process
//!   (`lean-gen serve`, NEVER in the build server's address space).
//! - Protocol surface (`ServeRequest`) strictly has `LoadImage`, `CheckUnit`, and `Stats` —
//!   explicitly **ZERO `assume`** and **ZERO `rewind`** commands, because every check executes
//!   inside an ephemeral prefix scope that dies with its request (`kc`).
//! - Automatically restarts the external resident server whenever its resident memory exceeds
//!   **2 GiB** (`RESIDENT_RSS_RESTART_BYTES = 2_147_483_648`).
//! - ALWAYS runs `tcb::checker::precheck::precheck_closed_stream` before forwarding any unit and
//!   verifies the pinned binary SHA-256 + `tcb::checker::supervisor` limits on every launch.
//! - ALWAYS tags every receipt emitted by the resident server with `CheckMode::ResidentServer`
//!   (`"learn-lean, resident"`), so `PerCommit`, `Nightly`, and `Release` gates strictly reject
//!   them (`tcb/checker/identity.toml`, `kernel/receipts.tl::receipt_satisfies_gate`).

use kernel::receipts::{
    CheckMode, GateExpectation, GateKind, Receipt, ReceiptParseErr, ReceiptReject,
    ValidatedReceipt, parse_receipt_ndjson, receipt_satisfies_gate, validate_receipt,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Prop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Trace;
use std::os::io::OsError;
use std::os::process::Pid;
use std::tools::blake3::Digest;
use tactics_api::attrs::simp;
use tcb::checker::precheck::{
    PinnedBaseSpec, PrecheckErr, PrecheckHeap, PrecheckSummary, precheck_closed_stream,
};
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, OsLaunchErr, REQUIRED_STACK_BUDGET_BYTES, ResourceLimits,
    SuperviseReject, SupervisorOs, has_nix_store_prefix, limits_valid,
};
use tcb::spec::prims::{Digest256, digest256_eq, digest256_is_nonzero};

// ---- Resident Server Constants (`kc`) ------------------------------------------------------

/// Resident memory threshold above which the server process restarts (`2 GiB`).
pub const RESIDENT_RSS_RESTART_BYTES: u64 = 2_147_483_648u64;

/// Default per-request wall timeout for interactive prefix-scope checks (`15 s`).
pub const DEFAULT_SERVE_REQUEST_TIMEOUT_MS: u64 = 15_000u64;

/// Canonical printed status label for receipts emitted by the resident server.
pub const RESIDENT_STATUS_LABEL: &'static str = "learn-lean, resident";

// ---- Protocol Requests & Server Stats (No `assume`, No `rewind`) ---------------------------

/// Closed wire request enum (`kc`).
///
/// Deliberately contains ONLY `LoadImage`, `CheckUnit`, and `Stats`: there is NO `Assume` and
/// NO `Rewind`, because each check runs inside an ephemeral prefix scope that dies with the call.
pub enum ServeRequest {
    /// Load a counted workspace environment image by content SHA-256 and path.
    LoadImage {
        /// Expected SHA-256 of the workspace image on disk.
        image_hash: Digest256,
        /// Filesystem path to the `.llimg` workspace image.
        image_path: String,
    },
    /// Check one pre-checked unit in a fresh ephemeral scope over `prefix_mark` of the loaded image.
    CheckUnit {
        /// Content digest of the unit being checked.
        unit_key: Digest,
        /// Block-boundary declaration prefix mark inside the loaded workspace image.
        prefix_mark: u64,
        /// Deterministic `lean4export 3.1.0` NDJSON bytes of the unit.
        unit_bytes: Vec<u8>,
        /// Exact expected declaration count enforced against truncation.
        expected_decls: u64,
    },
    /// Query current RSS, loaded image hash, and request counters from the resident server.
    Stats,
}

impl Drop for ServeRequest {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ServeRequest::LoadImage { image_hash: _, image_path } => {
                let _ = image_path;
            }
            ServeRequest::CheckUnit {
                unit_key: _,
                prefix_mark: _,
                unit_bytes,
                expected_decls: _,
            } => {
                let _ = unit_bytes;
            }
            ServeRequest::Stats => {}
        }
    }
}

/// Live telemetry snapshot returned by `ServeRequest::Stats`.
pub struct ServeStats {
    /// Current resident set size (RSS) of the external `lean-gen serve` child in bytes.
    pub rss_bytes: u64,
    /// Cumulative prefix-scope check requests answered since last restart.
    pub requests_served: u64,
    /// SHA-256 of the currently loaded workspace image, if any.
    pub loaded_image_hash: Option<Digest256>,
    /// Cumulative automatic restarts triggered (including `rss_bytes > 2 GiB`).
    pub restarts_total: u64,
}

impl Copy for ServeStats {
    open(pub) fn copy(&self) -> (r: ServeStats)
        ensures r == *self
    {
        ServeStats {
            rss_bytes: self.rss_bytes,
            requests_served: self.requests_served,
            loaded_image_hash: match self.loaded_image_hash {
                Option::Some(d) => Option::Some(Digest256 {
                    w0: d.w0,
                    w1: d.w1,
                    w2: d.w2,
                    w3: d.w3,
                }),
                Option::None => Option::None,
            },
            restarts_total: self.restarts_total,
        }
    }
}

impl Clone for ServeStats {
    open(pub) fn clone(&self) -> (c: ServeStats)
        ensures c == *self
    {
        self.copy()
    }
}

/// Configuration for the optional resident server driver.
pub struct ResidentServeConfig {
    /// Pinned `learn-lean` (`LeanGen`) binary identity verified by SHA-256 before every start.
    pub pin: CheckerPin,
    /// Pinned Lean 4.35.0 `Init` base closure specification.
    pub base_spec: PinnedBaseSpec,
    /// Hard OS resource bounds enforced on the child process (`RLIMIT_AS`, `RLIMIT_STACK >= 64 MiB`).
    pub limits: ResourceLimits,
    /// Resident memory restart ceiling in bytes (defaults to `RESIDENT_RSS_RESTART_BYTES` = 2 GiB).
    pub rss_restart_threshold_bytes: u64,
    /// Per-request wall timeout in milliseconds.
    pub request_timeout_ms: u64,
}

/// Raw reply returned by the external `lean-gen serve` child process.
pub struct ServeRawReply {
    /// Raw receipt NDJSON emitted by the resident process (always tagged `CheckMode::ResidentServer`).
    pub receipt_ndjson: Vec<u8>,
    /// Current child RSS in bytes reported after handling the request.
    pub rss_bytes: u64,
    /// Raw 32-bit `waitpid` status if the resident child exited or died (`Option::None` if still alive).
    pub died_wait_status: Option<u32>,
    /// True iff the per-request wall timeout expired and the server was killed and restarted.
    pub timed_out: bool,
    /// Elapsed wall time in milliseconds.
    pub wall_elapsed_ms: u64,
}

impl Drop for ServeRawReply {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ServeRawReply {
            receipt_ndjson,
            rss_bytes: _,
            died_wait_status: _,
            timed_out: _,
            wall_elapsed_ms: _,
        } = self;
        let _ = receipt_ndjson;
    }
}

/// Capability effect isolating external `lean-gen serve` process launch, framed RPC, and restart.
pub effect ServeOs {
    /// Spawns the SHA-256-verified external `lean-gen serve` binary under `limits`.
    fn spawn_server(
        nix_store_path: &[u8],
        limits: &ResourceLimits,
    ) -> Result<Pid, OsLaunchErr>;

    /// Sends a framed `ServeRequest` to resident child `pid` with a hard wall timeout.
    fn send_request(
        pid: Pid,
        req: &ServeRequest,
        timeout_ms: u64,
    ) -> Result<ServeRawReply, OsError>;

    /// Queries the current RSS of `pid` in bytes.
    fn query_rss_bytes(pid: Pid) -> Result<u64, OsError>;

    /// Terminates and reaps the external resident server `pid`.
    fn stop_server(pid: Pid) -> Result<(), OsError>;
}

/// Auditable refusal reason returned by `ResidentServerClient`.
pub enum ResidentCheckErr {
    /// Gate tier strictly forbids resident receipts (`PerCommit`, `Nightly`, or `Release`).
    GateForbidsResident(GateKind),
    /// Supplied `CheckerPin` is not `CheckerKind::LeanGen` or failed SHA-256 / Nix path check.
    InvalidPin(SuperviseReject),
    /// `tcb::checker::precheck::precheck_closed_stream` refused the input stream BEFORE dispatch.
    PrecheckFailed(PrecheckErr),
    /// Supervisor binary hash verification or process supervision failed.
    SuperviseFailed(SuperviseReject),
    /// No workspace image is currently loaded in the resident process.
    ImageNotLoaded,
    /// Emitted receipt failed parsing or TCB validation.
    ReceiptParseFailed(ReceiptParseErr),
    /// Emitted receipt failed `validate_receipt` (including key mismatch).
    ReceiptRejected(ReceiptReject),
    /// Resident server exceeded timeout or crashed and was restarted.
    ServerCrashedOrTimedOut,
    /// Underlying OS IPC failure.
    Os(OsError),
}

/// Verified edit-loop result returned by `ResidentServerClient::check_unit_edit_loop`.
///
/// Strictly tagged `CheckMode::ResidentServer` (`"learn-lean, resident"`) so no counted gate can
/// ever mistake it for a fresh-process receipt.
pub struct ResidentCheckResult {
    /// Verified TCB pre-check summary executed before contacting the resident server.
    pub precheck: PrecheckSummary,
    /// Validated edit-loop receipt summary (`validated.mode == CheckMode::ResidentServer`).
    pub validated: ValidatedReceipt,
    /// Complete parsed receipt (with `header.mode == CheckMode::ResidentServer`).
    pub receipt: Receipt,
    /// True iff the resident server was automatically restarted because RSS exceeded 2 GiB.
    pub restarted_for_rss: bool,
    /// Observed child RSS in bytes after the check.
    pub post_rss_bytes: u64,
}

impl Drop for ResidentCheckResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ResidentCheckResult {
            precheck: _,
            validated: _,
            receipt,
            restarted_for_rss: _,
            post_rss_bytes: _,
        } = self;
        let _ = receipt;
    }
}

// ---- Pure Policy & Memory-Cap Predicates ------------------------------------------------------------

/// Returns `true` iff `gate` permits resident server checks (`GateKind::EditLoop` ONLY).
///
/// Strictly returns `false` for `PerCommit`, `Nightly`, and `Release` (`tcb/checker/identity.toml`).
pub open(pub) fn resident_allowed_for_gate(gate: GateKind) -> (allowed: bool)
    ensures allowed <==> (gate == GateKind::EditLoop)
    ensures (gate != GateKind::EditLoop) ==> !allowed
{
    gate == GateKind::EditLoop
}

/// Returns `true` iff observed child RSS strictly exceeds `threshold_bytes` (default `2 GiB`),
/// requiring an automatic clean restart of the server process.
pub open(pub) fn should_restart_for_rss(rss_bytes: u64, threshold_bytes: u64) -> (restart: bool)
    ensures restart <==> (rss_bytes > threshold_bytes)
{
    rss_bytes > threshold_bytes
}

/// Copies a 4-word `Digest256` value.
fn copy_d256(d: &Digest256) -> (c: Digest256)
    ensures digest256_eq(&c, d)
{
    Digest256 { w0: d.w0, w1: d.w1, w2: d.w2, w3: d.w3 }
}

// ---- `ResidentServerClient` -------------------------------------------------------------------------

/// Supervised external client managing one optional `lean-gen serve` child process.
pub struct ResidentServerClient {
    cfg: ResidentServeConfig,
    child_pid: Option<Pid>,
    loaded_image: Option<(Digest256, String)>,
    stats: ServeStats,
}

impl Drop for ResidentServerClient {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ResidentServerClient { cfg: _, child_pid: _, loaded_image, stats: _ } = self;
        let _ = loaded_image;
    }
}

impl ResidentServerClient {
    /// Creates an idle `ResidentServerClient` (no child process spawned until `start`).
    pub fn new(cfg: ResidentServeConfig) -> (c: ResidentServerClient)
        requires cfg.rss_restart_threshold_bytes > 0u64
            && cfg.request_timeout_ms > 0u64
            && cfg.limits.stack_budget_bytes >= REQUIRED_STACK_BUDGET_BYTES
        ensures !c.is_running() && c.stats().restarts_total == 0u64
    {
        ResidentServerClient {
            cfg,
            child_pid: Option::None,
            loaded_image: Option::None,
            stats: ServeStats {
                rss_bytes: 0u64,
                requests_served: 0u64,
                loaded_image_hash: Option::None,
                restarts_total: 0u64,
            },
        }
    }

    /// Whether an external `lean-gen serve` child process is currently running.
    pub fn is_running(&self) -> (running: bool)
        ensures true
    {
        self.child_pid.is_some()
    }

    /// Borrows the active resident server configuration.
    pub fn config(&self) -> (c: &ResidentServeConfig)
        ensures true
    {
        &self.cfg
    }

    /// Returns a snapshot of the resident server's memory, request, and restart counters.
    pub fn stats(&self) -> (s: ServeStats)
        ensures true
    {
        self.stats.copy()
    }

    /// Verifies the pinned `lean-gen` binary's Nix path and SHA-256 via `SupervisorOs::sha256_file`
    /// and spawns the external `lean-gen serve` child under `self.cfg.limits`.
    pub fn start(&mut self) -> (r: Result<Pid, ResidentCheckErr>)
        with SupervisorOs + ServeOs + Trace + Alloc
        ensures match r {
            Result::Ok(_) => self.is_running(),
            Result::Err(_) => true,
        }
    {
        let is_lean_gen = match self.cfg.pin.kind {
            CheckerKind::LeanGen => true,
            _ => false,
        };
        if !is_lean_gen {
            return Result::Err(ResidentCheckErr::InvalidPin(
                SuperviseReject::GateDisallowedForPin,
            ));
        }
        if !has_nix_store_prefix(self.cfg.pin.nix_store_path)
            || !digest256_is_nonzero(&self.cfg.pin.expected_sha256)
        {
            return Result::Err(ResidentCheckErr::InvalidPin(
                SuperviseReject::InvalidNixStorePath,
            ));
        }
        if !limits_valid(&self.cfg.pin, &self.cfg.limits) {
            return Result::Err(ResidentCheckErr::InvalidPin(
                SuperviseReject::InvalidResourceLimits,
            ));
        }
        let disk_hash = match SupervisorOs::sha256_file(self.cfg.pin.nix_store_path) {
            Result::Ok(h) => h,
            Result::Err(e) => {
                return Result::Err(ResidentCheckErr::SuperviseFailed(
                    SuperviseReject::BinaryHashFailed(e),
                ));
            }
        };
        if !digest256_eq(&disk_hash, &self.cfg.pin.expected_sha256) {
            return Result::Err(ResidentCheckErr::SuperviseFailed(
                SuperviseReject::BinaryHashMismatch { actual: disk_hash },
            ));
        }
        let pid = match ServeOs::spawn_server(self.cfg.pin.nix_store_path, &self.cfg.limits) {
            Result::Ok(p) => p,
            Result::Err(e) => {
                return Result::Err(ResidentCheckErr::SuperviseFailed(
                    SuperviseReject::LaunchFailed(e),
                ));
            }
        };
        self.child_pid = Option::Some(pid);
        Result::Ok(pid)
    }

    /// Loads a counted workspace image into the running external `lean-gen serve` child.
    pub fn load_image(
        &mut self,
        image_hash: Digest256,
        image_path: &str,
    ) -> (r: Result<(), ResidentCheckErr>) with SupervisorOs + ServeOs + Trace + Alloc
        requires digest256_is_nonzero(&image_hash)
        ensures match r {
            Result::Ok(()) => self.is_running() && self.stats().loaded_image_hash.is_some(),
            Result::Err(_) => true,
        }
    {
        let pid = match self.child_pid {
            Option::Some(p) => p,
            Option::None => self.start()?,
        };
        let disk_hash = match SupervisorOs::sha256_file(image_path.as_bytes()) {
            Result::Ok(h) => h,
            Result::Err(e) => {
                return Result::Err(ResidentCheckErr::SuperviseFailed(
                    SuperviseReject::BinaryHashFailed(e),
                ));
            }
        };
        if !digest256_eq(&disk_hash, &image_hash) {
            return Result::Err(ResidentCheckErr::SuperviseFailed(
                SuperviseReject::BinaryHashMismatch { actual: disk_hash },
            ));
        }
        let req = ServeRequest::LoadImage {
            image_hash: copy_d256(&image_hash),
            image_path: String::from_str(image_path),
        };
        let reply = match ServeOs::send_request(pid, &req, self.cfg.request_timeout_ms) {
            Result::Ok(rep) => rep,
            Result::Err(e) => return Result::Err(ResidentCheckErr::Os(e)),
        };
        self.stats.rss_bytes = reply.rss_bytes;
        if reply.timed_out || reply.died_wait_status.is_some() {
            let _ = self.shutdown();
            return Result::Err(ResidentCheckErr::ServerCrashedOrTimedOut);
        }
        self.loaded_image = Option::Some((copy_d256(&image_hash), String::from_str(image_path)));
        self.stats.loaded_image_hash = Option::Some(copy_d256(&image_hash));
        Trace::label("checker_serve:load_image");
        Result::Ok(())
    }

    /// Checks one edited unit in an ephemeral prefix scope for `GateKind::EditLoop` ONLY:
    /// 1. Refuses `PerCommit`, `Nightly`, and `Release` gates unconditionally;
    /// 2. Restarts the resident child first if `rss_bytes > rss_restart_threshold_bytes` (`2 GiB`);
    /// 3. Runs `tcb::checker::precheck::precheck_closed_stream` BEFORE sending the unit;
    /// 4. Dispatches `ServeRequest::CheckUnit` over `prefix_mark` (zero `assume`, zero `rewind`);
    /// 5. Validates the receipt via `validate_receipt` and enforces `mode == CheckMode::ResidentServer`.
    pub fn check_unit_edit_loop(
        &mut self,
        unit_key: Digest,
        prefix_mark: u64,
        closed_stream_bytes: &[u8],
        unit_bytes: Vec<u8>,
        expected_merkle_keys: &HashMap<Digest, Digest>,
        expect: &GateExpectation,
    ) -> (r: Result<ResidentCheckResult, ResidentCheckErr>)
        with SupervisorOs + PrecheckHeap + ServeOs + Trace + Alloc + div
        requires self.config().base_spec.ndjson_records_count >= 2u64
            && self.config().base_spec.decl_records_count > 0u64
            && digest256_is_nonzero(&self.config().base_spec.ndjson_sha256)
        ensures !resident_allowed_for_gate(expect.gate) ==> match r {
            Result::Err(ResidentCheckErr::GateForbidsResident(g)) => g == expect.gate,
            _ => false,
        }
        ensures match r {
            Result::Ok(res) => expect.gate == GateKind::EditLoop
                && res.validated.mode == CheckMode::ResidentServer
                && res.receipt.header.mode == CheckMode::ResidentServer,
            Result::Err(_) => true,
        }
    {
        if !resident_allowed_for_gate(expect.gate) {
            return Result::Err(ResidentCheckErr::GateForbidsResident(expect.gate));
        }
        if self.loaded_image.is_none() {
            return Result::Err(ResidentCheckErr::ImageNotLoaded);
        }
        let precheck = match precheck_closed_stream(closed_stream_bytes, &self.cfg.base_spec) {
            Result::Ok(s) => s,
            Result::Err(e) => return Result::Err(ResidentCheckErr::PrecheckFailed(e)),
        };

        let mut restarted_for_rss = false;
        let mut pid = match self.child_pid {
            Option::Some(p) => p,
            Option::None => self.restart()?,
        };
        let pre_rss = match ServeOs::query_rss_bytes(pid) {
            Result::Ok(rss) => rss,
            Result::Err(_) => self.stats.rss_bytes,
        };
        self.stats.rss_bytes = pre_rss;
        if should_restart_for_rss(pre_rss, self.cfg.rss_restart_threshold_bytes) {
            pid = self.restart()?;
            restarted_for_rss = true;
        }

        let expected_decls = if expect.is_unit_receipt {
            precheck.unit_declarations
        } else {
            precheck.total_declarations
        };
        let req = ServeRequest::CheckUnit {
            unit_key,
            prefix_mark,
            unit_bytes,
            expected_decls,
        };
        let reply = match ServeOs::send_request(pid, &req, self.cfg.request_timeout_ms) {
            Result::Ok(rep) => rep,
            Result::Err(e) => return Result::Err(ResidentCheckErr::Os(e)),
        };
        if reply.timed_out || reply.died_wait_status.is_some() {
            let _ = self.restart();
            return Result::Err(ResidentCheckErr::ServerCrashedOrTimedOut);
        }
        let post_rss_bytes = reply.rss_bytes;
        self.stats.rss_bytes = post_rss_bytes;

        let receipt = match parse_receipt_ndjson(reply.receipt_ndjson.as_slice()) {
            Result::Ok(rec) => rec,
            Result::Err(e) => return Result::Err(ResidentCheckErr::ReceiptParseFailed(e)),
        };
        if receipt.header.mode != CheckMode::ResidentServer {
            return Result::Err(ResidentCheckErr::ReceiptRejected(
                ReceiptReject::ModeDisallowedForGate {
                    mode: receipt.header.mode,
                    gate: expect.gate,
                },
            ));
        }
        let validated = match validate_receipt(&receipt, expect, expected_merkle_keys, expected_decls) {
            Result::Ok(v) => v,
            Result::Err(e) => return Result::Err(ResidentCheckErr::ReceiptRejected(e)),
        };
        if validated.mode != CheckMode::ResidentServer {
            return Result::Err(ResidentCheckErr::ReceiptRejected(
                ReceiptReject::ModeDisallowedForGate {
                    mode: validated.mode,
                    gate: expect.gate,
                },
            ));
        }

        self.stats.requests_served = self.stats.requests_served.saturating_add(1u64);
        if should_restart_for_rss(post_rss_bytes, self.cfg.rss_restart_threshold_bytes) {
            let _ = self.restart();
            restarted_for_rss = true;
        }
        Trace::label(RESIDENT_STATUS_LABEL);
        Result::Ok(ResidentCheckResult {
            precheck,
            validated,
            receipt,
            restarted_for_rss,
            post_rss_bytes,
        })
    }

    /// Cleanly restarts the external `lean-gen serve` child and reloads the active workspace image
    /// (invoked automatically when RSS exceeds `2 GiB` or after a crash/timeout).
    pub fn restart(&mut self) -> (r: Result<Pid, ResidentCheckErr>)
        with SupervisorOs + ServeOs + Trace + Alloc
        ensures match r {
            Result::Ok(_) => self.is_running()
                && self.stats().restarts_total == old(self).stats().restarts_total + 1u64,
            Result::Err(_) => true,
        }
    {
        let _ = self.shutdown();
        let pid = self.start()?;
        self.stats.rss_bytes = 0u64;
        self.stats.requests_served = 0u64;
        let saved_image = match &self.loaded_image {
            Option::Some((h, p)) => Option::Some((copy_d256(h), String::from_str(p.as_str()))),
            Option::None => Option::None,
        };
        if let Option::Some((img_hash, img_path)) = saved_image {
            if digest256_is_nonzero(&img_hash) {
                self.load_image(img_hash, img_path.as_str())?;
            }
        }
        self.stats.restarts_total = self.stats.restarts_total + 1u64;
        Trace::label("checker_serve:restart");
        Result::Ok(pid)
    }

    /// Stops and reaps the external `lean-gen serve` child if running.
    pub fn shutdown(&mut self) -> (r: Result<(), ResidentCheckErr>) with ServeOs + Trace
        ensures !self.is_running()
    {
        let Option::Some(pid) = self.child_pid else {
            return Result::Ok(());
        };
        self.child_pid = Option::None;
        match ServeOs::stop_server(pid) {
            Result::Ok(()) => Result::Ok(()),
            Result::Err(e) => Result::Err(ResidentCheckErr::Os(e)),
        }
    }
}

// ---- Resident-Tag & Memory-Cap Laws --------------------------------------------------------

/// Resident checks are NEVER permitted on `PerCommit`, `Nightly`, or `Release` gates
/// (`tcb/checker/identity.toml`).
#[simp]
pub law resident_server_forbidden_on_counted_gates()
    ensures !resident_allowed_for_gate(GateKind::PerCommit)
        && !resident_allowed_for_gate(GateKind::Nightly)
        && !resident_allowed_for_gate(GateKind::Release)
    by crush([resident_allowed_for_gate]);

/// Every receipt tagged `CheckMode::ResidentServer` is rejected by `receipt_satisfies_gate` on
/// `PerCommit`, `Nightly`, and `Release`.
#[simp]
pub law resident_receipt_rejected_by_all_counted_gates()
    ensures !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::PerCommit)
        && !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::Nightly)
        && !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::Release)
    by crush([receipt_satisfies_gate]);

/// Exceeding the `2 GiB` resident memory threshold always triggers a clean restart.
#[simp]
pub law rss_over_2gib_triggers_restart(rss: u64)
    requires rss > RESIDENT_RSS_RESTART_BYTES
    ensures should_restart_for_rss(rss, RESIDENT_RSS_RESTART_BYTES)
    by crush([should_restart_for_rss]);
