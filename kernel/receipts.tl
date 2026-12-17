//! Checker verification receipt NDJSON parser and strict validator (`kernel/receipts.tl`).
//!
//! Parses and validates `learn-lean`, `tl-replay`, and `nanoda_bin` verification receipts
//! (`tcb/checker/{identity.toml, policy.toml, supervisor.tl}`).
//!
//! Records and verifies:
//! - checker binary identity and SHA-256 against pinned `CheckerPin`;
//! - strict structured-name policy ID and `policy.toml` SHA-256;
//! - pinned `Init` base image hash, starting image hash & prefix mark, and written end image hash;
//! - per-declaration checker-computed BLAKE3 key compared against `term/merkle`'s key;
//! - per-declaration transitive axiom footprint over structured hierarchical `StructuredName`s
//!   (never flattened strings, blocking `«Quot.sound»` and `«evil.ax»` self-collisions);
//! - per-declaration read set (every looked-up constant's type, value, or inductive data, misses
//!   included) and fired name-keyed reduction rules (14 accelerated `Nat` ops, `String.ofList`,
//!   `Char.ofNat`, `Quot.lift`);
//! - normalizer `enter` step count, fresh-vs-resident-vs-dev mode against the gate matrix
//!   (per-commit and nightly accept fresh processes only; releases accept zero receipts);
//! - supervised exit class decoded `WIFEXITED`-first via `tcb::checker::supervisor::decode_wait_status`
//!   so `SIGABRT` (`0x0006` / `0x0086`) never passes as clean exit `0`.

use export::prelude::{NameComponent, StructuredName};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fnops::Fn;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3::Digest;
use std::tools::json::{JsonError, JsonValue, NdjsonReader};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, ExitClass, REQUIRED_STACK_BUDGET_BYTES, SIG_ABRT, WaitStatus,
    classify_exit_code, decode_wait_status,
};
use tcb::spec::prims::{
    Digest256, WELL_KNOWN_COUNT, WellKnown, d256, digest256_eq, digest256_is_nonzero,
    is_accelerated_nat_op, well_known_at, well_known_entry,
};

// ---- Constants (`tcb/checker/policy.toml`, `tcb/checker/identity.toml`) -----------------------------

/// Expected receipt schema version (`1`).
pub const RECEIPT_SCHEMA_VERSION: u32 = 1u32;

/// Canonical strict two-axiom policy identifier from `tcb/checker/policy.toml`.
pub const STRICT_POLICY_ID: &str = "tactile-strict-two-axiom";

// ---- Execution modes, gates, and supervised exit classification -------------------------------------

/// Execution mode under which a checker produced a receipt (`kc`).
pub enum CheckMode {
    /// Fresh supervised OS process starting from empty env or a counted image prefix (gate-eligible).
    FreshProcess,
    /// Resident server (`"learn-lean, resident"`): edit-loop only, never gate-eligible.
    ResidentServer,
    /// Stage 2 in-process dev check: non-gate interactive feedback only, never gate-eligible.
    InProcessDev,
}

impl Copy for CheckMode {
    open(pub) fn copy(&self) -> (r: CheckMode)
        ensures r == *self
    {
        match self {
            CheckMode::FreshProcess => CheckMode::FreshProcess,
            CheckMode::ResidentServer => CheckMode::ResidentServer,
            CheckMode::InProcessDev => CheckMode::InProcessDev,
        }
    }
}

impl Clone for CheckMode {
    open(pub) fn clone(&self) -> (c: CheckMode)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CheckMode {
    open(pub) fn eq(&self, other: &CheckMode) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CheckMode::FreshProcess, CheckMode::FreshProcess)
            | (CheckMode::ResidentServer, CheckMode::ResidentServer)
            | (CheckMode::InProcessDev, CheckMode::InProcessDev) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CheckMode::eq]);
}

/// Gate tier evaluating whether a receipt is admissible (`tcb/checker/identity.toml`).
pub enum GateKind {
    /// Interactive edit loop: accepts `FreshProcess` and `ResidentServer` receipts.
    EditLoop,
    /// Per-commit gate: requires `FreshProcess` only (`accept_resident_receipts = false`).
    PerCommit,
    /// Nightly gate: requires cold `FreshProcess` across all four checkers (`accept_resident_receipts = false`).
    Nightly,
    /// Release gate: forbids all cached receipts and images (`accept_cached_receipts = false`).
    Release,
}

impl Copy for GateKind {
    open(pub) fn copy(&self) -> (r: GateKind)
        ensures r == *self
    {
        match self {
            GateKind::EditLoop => GateKind::EditLoop,
            GateKind::PerCommit => GateKind::PerCommit,
            GateKind::Nightly => GateKind::Nightly,
            GateKind::Release => GateKind::Release,
        }
    }
}

impl Clone for GateKind {
    open(pub) fn clone(&self) -> (c: GateKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for GateKind {
    open(pub) fn eq(&self, other: &GateKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (GateKind::EditLoop, GateKind::EditLoop)
            | (GateKind::PerCommit, GateKind::PerCommit)
            | (GateKind::Nightly, GateKind::Nightly)
            | (GateKind::Release, GateKind::Release) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([GateKind::eq]);
}

/// Normalized supervised process exit class recorded in every receipt (`kc`, `supervisor.tl`).
pub enum SupervisedExitClass {
    /// Clean normal `WIFEXITED(0)` acceptance with verified declaration count.
    Accepted,
    /// Checker exited normally and refused a declaration (`ExitClass::KernelRefused`).
    Refused {
        /// Non-zero OS exit code.
        exit_code: u8,
    },
    /// Resource budget exhausted (`too deep`, step limit, or `ExitClass::ResourceLimit`).
    Limit {
        /// Non-zero OS exit code.
        exit_code: u8,
    },
    /// Malformed or unsupported input stream (`ExitClass::BadInput`).
    BadInput {
        /// Non-zero OS exit code.
        exit_code: u8,
    },
    /// Internal checker fault or unexpected exit code (`ExitClass::InternalError`).
    Internal {
        /// Non-zero OS exit code.
        exit_code: u8,
    },
    /// Terminated by uncaught OS signal (`SIGABRT` `0x0006`/`0x0086`, `SIGKILL`, `SIGSEGV`).
    KilledBySignal {
        /// Signal number (`1..=126`).
        sig: u8,
        /// Whether a core dump bit (`0x80`) was set.
        core_dumped: bool,
    },
    /// Stopped by job-control or ptrace signal (`WIFSTOPPED`).
    Stopped {
        /// Stop signal number.
        stop_sig: u8,
    },
    /// Terminated after exceeding its configured wall-clock timeout.
    WallTimeout,
}

impl Copy for SupervisedExitClass {
    open(pub) fn copy(&self) -> (r: SupervisedExitClass)
        ensures r == *self
    {
        match self {
            SupervisedExitClass::Accepted => SupervisedExitClass::Accepted,
            SupervisedExitClass::Refused { exit_code } => SupervisedExitClass::Refused { exit_code: *exit_code },
            SupervisedExitClass::Limit { exit_code } => SupervisedExitClass::Limit { exit_code: *exit_code },
            SupervisedExitClass::BadInput { exit_code } => SupervisedExitClass::BadInput { exit_code: *exit_code },
            SupervisedExitClass::Internal { exit_code } => SupervisedExitClass::Internal { exit_code: *exit_code },
            SupervisedExitClass::KilledBySignal { sig, core_dumped } => SupervisedExitClass::KilledBySignal {
                sig: *sig,
                core_dumped: *core_dumped,
            },
            SupervisedExitClass::Stopped { stop_sig } => SupervisedExitClass::Stopped { stop_sig: *stop_sig },
            SupervisedExitClass::WallTimeout => SupervisedExitClass::WallTimeout,
        }
    }
}

impl Eq for SupervisedExitClass {
    open(pub) fn eq(&self, other: &SupervisedExitClass) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SupervisedExitClass::Accepted, SupervisedExitClass::Accepted)
            | (SupervisedExitClass::WallTimeout, SupervisedExitClass::WallTimeout) => true,
            (SupervisedExitClass::Refused { exit_code: a }, SupervisedExitClass::Refused { exit_code: b })
            | (SupervisedExitClass::Limit { exit_code: a }, SupervisedExitClass::Limit { exit_code: b })
            | (SupervisedExitClass::BadInput { exit_code: a }, SupervisedExitClass::BadInput { exit_code: b })
            | (SupervisedExitClass::Internal { exit_code: a }, SupervisedExitClass::Internal { exit_code: b }) => *a == *b,
            (
                SupervisedExitClass::KilledBySignal { sig: sa, core_dumped: ca },
                SupervisedExitClass::KilledBySignal { sig: sb, core_dumped: cb },
            ) => *sa == *sb && *ca == *cb,
            (SupervisedExitClass::Stopped { stop_sig: a }, SupervisedExitClass::Stopped { stop_sig: b }) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SupervisedExitClass::eq]);
}

/// Strictly classifies raw `waitpid` status + timeout + stderr using `supervisor::decode_wait_status`
/// (`WIFEXITED` before `WEXITSTATUS`), ensuring `SIGABRT` (`0x0006`/`0x0086`) is never `Accepted`.
pub open(pub) fn classify_supervised_exit(
    kind: &CheckerKind,
    raw_wait_status: u32,
    timed_out: bool,
    stderr: &[u8],
) -> (cls: SupervisedExitClass)
    ensures timed_out ==> cls == SupervisedExitClass::WallTimeout
    ensures (!timed_out && ((raw_wait_status & 0x7fu32) != 0u32)) ==> cls != SupervisedExitClass::Accepted
{
    if timed_out {
        return SupervisedExitClass::WallTimeout;
    }
    match decode_wait_status(raw_wait_status) {
        WaitStatus::Signaled { sig, core_dumped } => SupervisedExitClass::KilledBySignal { sig, core_dumped },
        WaitStatus::Stopped(stop_sig) => SupervisedExitClass::Stopped { stop_sig },
        WaitStatus::Exited(code) => match classify_exit_code(kind, code, stderr) {
            ExitClass::CleanZero => SupervisedExitClass::Accepted,
            ExitClass::KernelRefused => SupervisedExitClass::Refused { exit_code: code },
            ExitClass::BadInput => SupervisedExitClass::BadInput { exit_code: code },
            ExitClass::ResourceLimit => SupervisedExitClass::Limit { exit_code: code },
            ExitClass::InternalError => SupervisedExitClass::Internal { exit_code: code },
        },
    }
}

/// Whether `cls` represents a clean supervised acceptance (`SupervisedExitClass::Accepted` only).
pub open(pub) fn exit_class_is_accepted(cls: &SupervisedExitClass) -> (ok: bool)
    ensures ok <==> (*cls == SupervisedExitClass::Accepted)
{
    match cls {
        SupervisedExitClass::Accepted => true,
        _ => false,
    }
}

/// Whether a receipt produced under `mode` is eligible for `gate` (`tcb/checker/identity.toml`).
///
/// - `GateKind::Release`: NEVER accepts any receipt (`false` for every mode).
/// - `GateKind::PerCommit` / `GateKind::Nightly`: accepts `CheckMode::FreshProcess` only.
/// - `GateKind::EditLoop`: accepts `CheckMode::FreshProcess` and `CheckMode::ResidentServer`.
pub open(pub) fn receipt_satisfies_gate(mode: CheckMode, gate: GateKind) -> (ok: bool)
    ensures (gate == GateKind::Release) ==> !ok
    ensures (mode == CheckMode::InProcessDev) ==> !ok
{
    match gate {
        GateKind::Release => false,
        GateKind::PerCommit | GateKind::Nightly => mode == CheckMode::FreshProcess,
        GateKind::EditLoop => mode == CheckMode::FreshProcess || mode == CheckMode::ResidentServer,
    }
}

// ---- Read-set entries, fired name-keyed rules, and declaration receipts (`kc`) ----------------------

/// Which store query method produced a read-set log entry (`extracted.rs` lookup instrumentation).
pub enum LookupKind {
    /// Constant header / type lookup (`find_const`).
    ConstType,
    /// Constant body / value lookup (`find_defn`, `find_value`, lazy delta unfolding).
    ConstValue,
    /// Inductive / constructor / recursor metadata lookup.
    InductiveData,
}

impl Copy for LookupKind {
    open(pub) fn copy(&self) -> (r: LookupKind)
        ensures r == *self
    {
        match self {
            LookupKind::ConstType => LookupKind::ConstType,
            LookupKind::ConstValue => LookupKind::ConstValue,
            LookupKind::InductiveData => LookupKind::InductiveData,
        }
    }
}

impl Eq for LookupKind {
    open(pub) fn eq(&self, other: &LookupKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (LookupKind::ConstType, LookupKind::ConstType)
            | (LookupKind::ConstValue, LookupKind::ConstValue)
            | (LookupKind::InductiveData, LookupKind::InductiveData) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([LookupKind::eq]);
}

/// Result observed by the checker for one read-set lookup (misses are recorded explicitly, `kc`).
pub enum ReadOutcome {
    /// Lookup returned data whose canonical content digest was `content_hash`.
    Found(Digest),
    /// Lookup found no entry in the environment (`None`); adding that constant invalidates a hit.
    Missing,
}

impl Copy for ReadOutcome {
    open(pub) fn copy(&self) -> (r: ReadOutcome)
        ensures r == *self
    {
        match self {
            ReadOutcome::Found(d) => ReadOutcome::Found(d.copy()),
            ReadOutcome::Missing => ReadOutcome::Missing,
        }
    }
}

impl Eq for ReadOutcome {
    open(pub) fn eq(&self, other: &ReadOutcome) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ReadOutcome::Found(a), ReadOutcome::Found(b)) => a.eq(b),
            (ReadOutcome::Missing, ReadOutcome::Missing) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ReadOutcome::eq, Digest::eq_spec]);
}

/// One constant lookup logged by `learn-lean` while checking a declaration.
pub struct ReadSetEntry {
    /// Structured name of the queried constant.
    pub const_name: StructuredName,
    /// Which lookup method (`ConstType`, `ConstValue`, or `InductiveData`) was invoked.
    pub kind: LookupKind,
    /// Observed content hash or `ReadOutcome::Missing`.
    pub outcome: ReadOutcome,
}

impl Drop for ReadSetEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReadSetEntry { const_name, kind: _, outcome: _ } = self;
        let _ = const_name;
    }
}

/// A name-keyed reduction rule fired by the checker without unfolding a body (`kc`).
///
/// Covers the 14 accelerated `Nat` operations (`Nat.add`..`Nat.shiftRight`), `String.ofList`,
/// `Char.ofNat`, and `Quot.lift`. Recording fired rules beside the pinned `def_hash` blocks
/// statement-hash aliasing such as `Nat.add 2 3 = 6` vs `Nat.mul 2 3 = 6`.
pub struct FiredRule {
    /// Structured name of the fired well-known rule.
    pub rule_name: StructuredName,
    /// Corresponding well-known constant tag.
    pub well_known: WellKnown,
    /// Pinned `encodeConstantInfo` SHA-256 of the base definition active during the check.
    pub pinned_def_hash: Digest256,
}

impl Drop for FiredRule {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FiredRule { rule_name, well_known: _, pinned_def_hash: _ } = self;
        let _ = rule_name;
    }
}

/// Kind of declaration reported in a `DeclReceipt`.
pub enum ReceiptDeclKind {
    Def,
    Thm,
    Opaque,
    Quot,
    Inductive,
    Ctor,
    Rec,
    /// Unit axioms are always refused by `validate_receipt`; only pinned base axioms are legal.
    Axiom,
}

impl Copy for ReceiptDeclKind {
    open(pub) fn copy(&self) -> (r: ReceiptDeclKind)
        ensures r == *self
    {
        match self {
            ReceiptDeclKind::Def => ReceiptDeclKind::Def,
            ReceiptDeclKind::Thm => ReceiptDeclKind::Thm,
            ReceiptDeclKind::Opaque => ReceiptDeclKind::Opaque,
            ReceiptDeclKind::Quot => ReceiptDeclKind::Quot,
            ReceiptDeclKind::Inductive => ReceiptDeclKind::Inductive,
            ReceiptDeclKind::Ctor => ReceiptDeclKind::Ctor,
            ReceiptDeclKind::Rec => ReceiptDeclKind::Rec,
            ReceiptDeclKind::Axiom => ReceiptDeclKind::Axiom,
        }
    }
}

impl Eq for ReceiptDeclKind {
    open(pub) fn eq(&self, other: &ReceiptDeclKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ReceiptDeclKind::Def, ReceiptDeclKind::Def)
            | (ReceiptDeclKind::Thm, ReceiptDeclKind::Thm)
            | (ReceiptDeclKind::Opaque, ReceiptDeclKind::Opaque)
            | (ReceiptDeclKind::Quot, ReceiptDeclKind::Quot)
            | (ReceiptDeclKind::Inductive, ReceiptDeclKind::Inductive)
            | (ReceiptDeclKind::Ctor, ReceiptDeclKind::Ctor)
            | (ReceiptDeclKind::Rec, ReceiptDeclKind::Rec)
            | (ReceiptDeclKind::Axiom, ReceiptDeclKind::Axiom) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ReceiptDeclKind::eq]);
}

/// Per-declaration receipt record emitted by `learn-lean` (`kc`).
pub struct DeclReceipt {
    /// Structured hierarchical name of the checked declaration.
    pub name: StructuredName,
    /// Declaration kind (`Def`, `Thm`, `Opaque`, `Quot`, `Inductive`, `Ctor`, `Rec`, `Axiom`).
    pub kind: ReceiptDeclKind,
    /// Injective declaration key computed by the checker itself (compared with `term/merkle`).
    pub checker_key: Digest,
    /// Transitive axiom footprint as structured hierarchical names (`<= {["propext"], ["Quot","sound"]}`).
    pub axioms: Vec<StructuredName>,
    /// Complete read set logged during typechecking (constants and misses).
    pub read_set: Vec<ReadSetEntry>,
    /// Name-keyed kernel reduction rules fired during typechecking.
    pub fired_rules: Vec<FiredRule>,
    /// Deterministic normalizer `enter` steps executed while checking this declaration.
    pub enter_steps: u64,
}

impl Drop for DeclReceipt {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DeclReceipt {
            name,
            kind: _,
            checker_key: _,
            axioms,
            read_set,
            fired_rules,
            enter_steps: _,
        } = self;
        let _ = (name, axioms, read_set, fired_rules);
    }
}

/// Run-level header emitted on line 1 of a receipt NDJSON file (`kc`).
pub struct ReceiptHeader {
    /// Receipt format version (must equal `RECEIPT_SCHEMA_VERSION`).
    pub schema_version: u32,
    /// Which pinned checker binary produced this receipt.
    pub checker_kind: CheckerKind,
    /// Pinned checker identifier (e.g. `"learn-lean-gen-15ca658"`).
    pub checker_id: String,
    /// On-disk SHA-256 of the executed checker binary.
    pub binary_sha256: Digest256,
    /// Checker configuration name (e.g. `"Gen"`, `"RefNoMemoProvedBignum"`).
    pub configuration: String,
    /// CLI flags passed to the checker binary.
    pub flags: Vec<String>,
    /// Policy identifier (must equal `STRICT_POLICY_ID`).
    pub policy_id: String,
    /// SHA-256 of `tcb/checker/policy.toml`.
    pub policy_hash: Digest256,
    /// Stack budget configured on the checker (`>= 64 MiB`).
    pub stack_budget_bytes: u64,
    /// Pinned Lean 4.35.0 `Init` base image SHA-256.
    pub base_image_hash: Digest256,
    /// Starting environment image SHA-256 (`Option::None` for cold start from empty environment).
    pub start_image_hash: Option<Digest256>,
    /// Block-boundary declaration prefix mark inside `start_image_hash` (`0` for cold start).
    pub start_prefix_mark: u64,
    /// Written environment image SHA-256 (`Option::Some` on a counted run that persisted an image).
    pub end_image_hash: Option<Digest256>,
    /// BLAKE3 digest of the input NDJSON stream checked by this run.
    pub stream_blake3: Digest,
    /// Fresh-process, resident-server, or in-process-dev execution mode.
    pub mode: CheckMode,
}

impl Drop for ReceiptHeader {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReceiptHeader {
            schema_version: _,
            checker_kind: _,
            checker_id,
            binary_sha256: _,
            configuration,
            flags,
            policy_id,
            policy_hash: _,
            stack_budget_bytes: _,
            base_image_hash: _,
            start_image_hash: _,
            start_prefix_mark: _,
            end_image_hash: _,
            stream_blake3: _,
            mode: _,
        } = self;
        let _ = (checker_id, configuration, flags, policy_id);
    }
}

/// Final verdict record closing a receipt NDJSON file.
pub struct ReceiptVerdict {
    /// Supervised exit classification decoded `WIFEXITED`-first.
    pub exit_class: SupervisedExitClass,
    /// Raw 32-bit POSIX `waitpid` status word observed by `tcb::checker::supervisor`.
    pub raw_wait_status: u32,
    /// Total declarations verified by the checker (`--stats` count).
    pub verified_declarations: u64,
    /// Count of unsafe or partial declarations observed (must be `0`).
    pub unsafe_or_partial_observed: u64,
    /// Wall-clock duration in milliseconds.
    pub wall_elapsed_ms: u64,
}

impl Copy for ReceiptVerdict {
    open(pub) fn copy(&self) -> (r: ReceiptVerdict)
        ensures r == *self
    {
        ReceiptVerdict {
            exit_class: self.exit_class.copy(),
            raw_wait_status: self.raw_wait_status,
            verified_declarations: self.verified_declarations,
            unsafe_or_partial_observed: self.unsafe_or_partial_observed,
            wall_elapsed_ms: self.wall_elapsed_ms,
        }
    }
}

/// Complete parsed verification receipt covering one supervised checker run.
pub struct Receipt {
    /// Run header with binary/policy/image hashes and execution mode.
    pub header: ReceiptHeader,
    /// Per-declaration receipts in emission order.
    pub decls: Vec<DeclReceipt>,
    /// Final supervised exit status and verified declaration counts.
    pub verdict: ReceiptVerdict,
}

impl Drop for Receipt {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Receipt { header, decls, verdict: _ } = self;
        let _ = (header, decls);
    }
}

// ---- Parsing, key validation, gate policy checking, and read-set hit matching -----------------------

/// Error returned while parsing a receipt NDJSON stream.
pub enum ReceiptParseErr {
    /// Empty receipt stream (missing header and verdict).
    EmptyStream,
    /// Underlying RFC 8259 JSON syntax error on a receipt line.
    Json(JsonError),
    /// Missing or invalid `"header"` record on line 1.
    MissingHeader,
    /// Missing or invalid `"verdict"` trailer record.
    MissingVerdict,
    /// Unrecognized or malformed field value on 1-based `line`.
    MalformedField {
        /// 1-based NDJSON line number.
        line: usize,
    },
    /// Invalid hexadecimal SHA-256 or BLAKE3 digest on 1-based `line`.
    InvalidDigest {
        /// 1-based NDJSON line number.
        line: usize,
    },
}

/// Expected gate pins and policy digests against which a `Receipt` is validated.
pub struct GateExpectation {
    /// Target gate tier (`EditLoop`, `PerCommit`, `Nightly`, or `Release`).
    pub gate: GateKind,
    /// Pinned checker binary identity and expected SHA-256 (`tcb/checker/identity.toml`).
    pub pin: CheckerPin,
    /// Expected SHA-256 of `tcb/checker/policy.toml`.
    pub expected_policy_hash: Digest256,
    /// Expected pinned Lean 4.35.0 `Init` base image SHA-256.
    pub expected_base_image_hash: Digest256,
    /// Expected starting image SHA-256 (`Option::None` requires cold start from empty env).
    pub expected_start_image_hash: Option<Digest256>,
    /// Whether this receipt covers a unit (forbidding any `ReceiptDeclKind::Axiom`).
    pub is_unit_receipt: bool,
}

/// Specific auditable reason `validate_receipt` refused a receipt.
pub enum ReceiptReject {
    /// Releases forbid all cached receipts.
    ReleaseForbidsReceipts,
    /// Receipt execution mode (`ResidentServer` or `InProcessDev`) is disallowed for `gate`.
    ModeDisallowedForGate {
        /// Observed execution mode.
        mode: CheckMode,
        /// Target gate tier.
        gate: GateKind,
    },
    /// Pinned checker is not authorized for counted gates (`!pin.counts_for_gates`).
    PinDisallowedForGate,
    /// Unsupported receipt schema version.
    UnsupportedSchemaVersion {
        /// Observed schema version.
        found: u32,
    },
    /// Receipt binary SHA-256 does not match `GateExpectation::pin.expected_sha256`.
    BinaryHashMismatch {
        /// Digest recorded in receipt.
        actual: Digest256,
    },
    /// Receipt policy ID or `policy.toml` SHA-256 does not match the strict two-axiom pin.
    PolicyMismatch,
    /// Receipt stack budget is below the record checker's `64 MiB` floor.
    StackBudgetTooSmall {
        /// Observed stack budget in bytes.
        found_bytes: u64,
    },
    /// Pinned `Init` base image hash or starting image hash does not match expectation.
    ImageHashMismatch,
    /// Supervised exit class was not `SupervisedExitClass::Accepted` (including `SIGABRT`/timeout).
    NotAccepted {
        /// Observed supervised exit class.
        exit_class: SupervisedExitClass,
    },
    /// Raw `waitpid` status carried non-zero signal bits despite claiming acceptance.
    RawWaitStatusSignaled {
        /// Raw `waitpid` status word.
        raw_wait_status: u32,
    },
    /// Checker observed one or more unsafe or partial declarations.
    UnsafeOrPartialObserved {
        /// Count observed.
        count: u64,
    },
    /// Verified declaration count did not match expected unit declaration count (truncation guard).
    DeclarationCountMismatch {
        /// Expected declaration count.
        expected: u64,
        /// Count reported in receipt verdict / decl array.
        found: u64,
    },
    /// A unit receipt contained a declared `axiom` (`policy.toml`: `max_unit_axioms = 0`).
    UnitDeclaredAxiom {
        /// Index of offending declaration in `receipt.decls`.
        decl_index: usize,
    },
    /// A declaration's structured-name axiom footprint contained an axiom outside `{propext, Quot.sound}`.
    UnpermittedAxiom {
        /// Index of offending declaration in `receipt.decls`.
        decl_index: usize,
    },
    /// key mismatch: the checker's own key disagreed with `term/merkle`'s expected key.
    CheckerKeyMismatch {
        /// Index of offending declaration in `receipt.decls`.
        decl_index: usize,
        /// Key computed by `term/merkle`.
        expected_merkle_key: Digest,
        /// Key computed by `learn-lean` from what it actually checked.
        checker_key: Digest,
    },
    /// A declaration listed in the receipt had no expected `term/merkle` key entry.
    UnexpectedDeclaration {
        /// Index of unexpected declaration in `receipt.decls`.
        decl_index: usize,
    },
    /// A fired name-keyed rule's `pinned_def_hash` did not match the `well_known_entry`.
    FiredRuleHashMismatch {
        /// Index of offending declaration in `receipt.decls`.
        decl_index: usize,
        /// Index of offending rule inside `decl.fired_rules`.
        rule_index: usize,
    },
}

/// Summary of a validated receipt that passed every TCB and check.
pub struct ValidatedReceipt {
    /// Verified checker binary SHA-256.
    pub binary_sha256: Digest256,
    /// Verified stream BLAKE3 digest.
    pub stream_blake3: Digest,
    /// Verified declaration count.
    pub verified_declarations: u64,
    /// Total normalizer `enter` steps summed across all declarations in the receipt.
    pub total_enter_steps: u64,
    /// Execution mode verified against the requested gate.
    pub mode: CheckMode,
}

/// Reason a cached `DeclReceipt` missed against the current environment's read set (`kc`).
pub enum ReadSetMiss {
    /// A logged lookup's outcome (content hash or `Missing` -> `Found`) changed.
    EntryChanged {
        /// Index inside `decl.read_set`.
        entry_index: usize,
    },
    /// A fired name-keyed rule no longer matches its pinned definition hash.
    FiredRuleChanged {
        /// Index inside `decl.fired_rules`.
        rule_index: usize,
    },
}

/// declaration-key comparison: returns `true` iff `learn-lean`'s `checker_key` equals
/// `term/merkle`'s `expected_merkle_key` byte for byte.
pub open(pub) fn check_receipt_key_match(
    expected_merkle_key: &Digest,
    checker_key: &Digest,
) -> (matched: bool)
    ensures matched <==> (*expected_merkle_key == *checker_key)
{
    expected_merkle_key.eq(checker_key)
}

/// Verifies that every structured axiom name in `axioms` is inside `{["propext"], ["Quot", "sound"]}`.
pub fn check_structured_axioms(axioms: &[StructuredName]) -> (ok: bool)
    ensures axioms.len() == 0usize ==> ok
{
    for i in 0usize..axioms.len() {
        if !axioms[i].is_allowed_axiom() {
            return false;
        }
    }
    true
}

/// Verifies that a fired name-keyed rule matches its `well_known_entry` structured name and
/// pinned `encodeConstantInfo` SHA-256 definition hash.
pub fn check_fired_rule_pin(rule: &FiredRule) -> (ok: bool)
    ensures ok ==> digest256_is_nonzero(&rule.pinned_def_hash)
{
    let entry = well_known_entry(&rule.well_known);
    let _ = is_accelerated_nat_op(&rule.well_known);
    rule.rule_name.matches_kernel_name(&entry.kernel_name)
        && digest256_eq(&rule.pinned_def_hash, &entry.def_hash)
}

// ---- JSON receipt decoding helpers (strict structured-name decoding, zero flattening) ---------------

fn receipt_hex_nibble(b: u8) -> Option<u64> {
    if b'0' <= b && b <= b'9' {
        Option::Some((b - b'0') as u64)
    } else if b'a' <= b && b <= b'f' {
        Option::Some(((b - b'a') + 10u8) as u64)
    } else if b'A' <= b && b <= b'F' {
        Option::Some(((b - b'A') + 10u8) as u64)
    } else {
        Option::None
    }
}

fn parse_digest256_hex(hex: &str, line: usize) -> Result<Digest256, ReceiptParseErr> {
    let bs = hex.as_bytes();
    if bs.len() != 64usize {
        return Result::Err(ReceiptParseErr::InvalidDigest { line });
    }
    let mut words: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    for w in 0usize..4usize {
        let mut acc: u64 = 0u64;
        for j in 0usize..16usize {
            let Option::Some(nib) = receipt_hex_nibble(bs[(w * 16usize) + j]) else {
                return Result::Err(ReceiptParseErr::InvalidDigest { line });
            };
            acc = (acc << 4u32) | nib;
        }
        words[w] = acc;
    }
    Result::Ok(d256(words[0usize], words[1usize], words[2usize], words[3usize]))
}

fn parse_blake3_hex(hex: &str, line: usize) -> Result<Digest, ReceiptParseErr> {
    match Digest::from_hex(hex) {
        Result::Ok(d) => Result::Ok(d),
        Result::Err(_) => Result::Err(ReceiptParseErr::InvalidDigest { line }),
    }
}

fn json_as_u64_checked(v: &JsonValue, line: usize) -> Result<u64, ReceiptParseErr> {
    match v {
        JsonValue::Uint(n) => Result::Ok(*n),
        JsonValue::Int(n) => {
            if *n < 0i64 {
                Result::Err(ReceiptParseErr::MalformedField { line })
            } else {
                Result::Ok((*n).cast_unsigned())
            }
        }
        _ => Result::Err(ReceiptParseErr::MalformedField { line }),
    }
}

fn json_as_u32_checked(v: &JsonValue, line: usize) -> Result<u32, ReceiptParseErr> {
    let raw = json_as_u64_checked(v, line)?;
    if raw > (u32::MAX as u64) {
        Result::Err(ReceiptParseErr::MalformedField { line })
    } else {
        Result::Ok(u32::narrow(raw))
    }
}

fn json_as_u8_checked(v: &JsonValue, line: usize) -> Result<u8, ReceiptParseErr> {
    let raw = json_as_u64_checked(v, line)?;
    if raw > (u8::MAX as u64) {
        Result::Err(ReceiptParseErr::MalformedField { line })
    } else {
        Result::Ok(u8::narrow(raw))
    }
}

fn json_req_str_owned(obj: &JsonValue, key: &str, line: usize) -> Result<String, ReceiptParseErr> with Alloc {
    let Option::Some(val) = obj.get_field(key) else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let Option::Some(s) = val.as_str() else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    Result::Ok(String::from_str(s))
}

fn json_req_u64(obj: &JsonValue, key: &str, line: usize) -> Result<u64, ReceiptParseErr> {
    let Option::Some(val) = obj.get_field(key) else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    json_as_u64_checked(val, line)
}

fn json_req_u32(obj: &JsonValue, key: &str, line: usize) -> Result<u32, ReceiptParseErr> {
    let Option::Some(val) = obj.get_field(key) else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    json_as_u32_checked(val, line)
}

fn json_req_digest256(obj: &JsonValue, key: &str, line: usize) -> Result<Digest256, ReceiptParseErr> {
    let Option::Some(val) = obj.get_field(key) else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let Option::Some(s) = val.as_str() else {
        return Result::Err(ReceiptParseErr::InvalidDigest { line });
    };
    parse_digest256_hex(s, line)
}

fn json_opt_digest256(obj: &JsonValue, key: &str, line: usize) -> Result<Option<Digest256>, ReceiptParseErr> {
    let Option::Some(val) = obj.get_field(key) else {
        return Result::Ok(Option::None);
    };
    if val.is_null() {
        return Result::Ok(Option::None);
    }
    let Option::Some(s) = val.as_str() else {
        return Result::Err(ReceiptParseErr::InvalidDigest { line });
    };
    let d = parse_digest256_hex(s, line)?;
    Result::Ok(Option::Some(d))
}

fn json_req_blake3(obj: &JsonValue, key: &str, line: usize) -> Result<Digest, ReceiptParseErr> {
    let Option::Some(val) = obj.get_field(key) else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let Option::Some(s) = val.as_str() else {
        return Result::Err(ReceiptParseErr::InvalidDigest { line });
    };
    parse_blake3_hex(s, line)
}

/// Parses a structured hierarchical Lean `Name` strictly as a JSON array of typed components
/// (string segment, numeric segment, or `{"str":..}`/`{"num":..}`/`{"kind":..,"value":..}` object).
/// Never accepts or splits a flattened dotted string.
fn parse_structured_name_json(val: &JsonValue, line: usize) -> Result<StructuredName, ReceiptParseErr> with Alloc {
    let JsonValue::Array(items) = val else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let mut comps = Vec::<NameComponent>::with_capacity(items.len());
    for i in 0usize..items.len() {
        match &items[i] {
            JsonValue::Str(s) => {
                comps.push(NameComponent::Str(s.clone()));
            }
            JsonValue::Uint(n) => {
                comps.push(NameComponent::Num(*n));
            }
            JsonValue::Int(n) => {
                if *n < 0i64 {
                    return Result::Err(ReceiptParseErr::MalformedField { line });
                }
                comps.push(NameComponent::Num((*n).cast_unsigned()));
            }
            JsonValue::Object(_) => {
                if let Option::Some(sv) = items[i].get_field("str") {
                    let Option::Some(s) = sv.as_str() else {
                        return Result::Err(ReceiptParseErr::MalformedField { line });
                    };
                    comps.push(NameComponent::Str(String::from_str(s)));
                } else if let Option::Some(nv) = items[i].get_field("num") {
                    let n = json_as_u64_checked(nv, line)?;
                    comps.push(NameComponent::Num(n));
                } else if let Option::Some(kv) = items[i].get_field("kind") {
                    let Option::Some(ks) = kv.as_str() else {
                        return Result::Err(ReceiptParseErr::MalformedField { line });
                    };
                    let Option::Some(vv) = items[i].get_field("value") else {
                        return Result::Err(ReceiptParseErr::MalformedField { line });
                    };
                    if ks == "str" {
                        let Option::Some(s) = vv.as_str() else {
                            return Result::Err(ReceiptParseErr::MalformedField { line });
                        };
                        comps.push(NameComponent::Str(String::from_str(s)));
                    } else if ks == "num" {
                        let n = json_as_u64_checked(vv, line)?;
                        comps.push(NameComponent::Num(n));
                    } else {
                        return Result::Err(ReceiptParseErr::MalformedField { line });
                    }
                } else {
                    return Result::Err(ReceiptParseErr::MalformedField { line });
                }
            }
            _ => return Result::Err(ReceiptParseErr::MalformedField { line }),
        }
    }
    Result::Ok(StructuredName { components: comps })
}

fn parse_checker_kind_str(s: &str, line: usize) -> Result<CheckerKind, ReceiptParseErr> {
    if s == "lean_gen" || s == "lean-gen" || s == "LeanGen" {
        Result::Ok(CheckerKind::LeanGen)
    } else if s == "lean_gen_ref" || s == "lean-gen-ref" || s == "LeanGenRef" {
        Result::Ok(CheckerKind::LeanGenRef)
    } else if s == "tl_replay" || s == "tl-replay" || s == "TlReplay" {
        Result::Ok(CheckerKind::TlReplay)
    } else if s == "nanoda" || s == "nanoda_bin" || s == "Nanoda" {
        Result::Ok(CheckerKind::Nanoda)
    } else {
        Result::Err(ReceiptParseErr::MalformedField { line })
    }
}

fn parse_check_mode_str(s: &str, line: usize) -> Result<CheckMode, ReceiptParseErr> {
    if s == "fresh" || s == "fresh_process" || s == "FreshProcess" {
        Result::Ok(CheckMode::FreshProcess)
    } else if s == "resident"
        || s == "resident_server"
        || s == "learn-lean, resident"
        || s == "ResidentServer"
    {
        Result::Ok(CheckMode::ResidentServer)
    } else if s == "in_process_dev" || s == "dev" || s == "InProcessDev" {
        Result::Ok(CheckMode::InProcessDev)
    } else {
        Result::Err(ReceiptParseErr::MalformedField { line })
    }
}

fn parse_decl_kind_str(s: &str, line: usize) -> Result<ReceiptDeclKind, ReceiptParseErr> {
    if s == "def" || s == "Def" {
        Result::Ok(ReceiptDeclKind::Def)
    } else if s == "thm" || s == "Thm" {
        Result::Ok(ReceiptDeclKind::Thm)
    } else if s == "opaque" || s == "Opaque" {
        Result::Ok(ReceiptDeclKind::Opaque)
    } else if s == "quot" || s == "Quot" {
        Result::Ok(ReceiptDeclKind::Quot)
    } else if s == "inductive" || s == "Inductive" {
        Result::Ok(ReceiptDeclKind::Inductive)
    } else if s == "ctor" || s == "Ctor" {
        Result::Ok(ReceiptDeclKind::Ctor)
    } else if s == "rec" || s == "Rec" {
        Result::Ok(ReceiptDeclKind::Rec)
    } else if s == "axiom" || s == "Axiom" {
        Result::Ok(ReceiptDeclKind::Axiom)
    } else {
        Result::Err(ReceiptParseErr::MalformedField { line })
    }
}

fn parse_lookup_kind_str(s: &str, line: usize) -> Result<LookupKind, ReceiptParseErr> {
    if s == "const_type" || s == "find_const" || s == "ConstType" {
        Result::Ok(LookupKind::ConstType)
    } else if s == "const_value" || s == "find_value" || s == "find_defn" || s == "ConstValue" {
        Result::Ok(LookupKind::ConstValue)
    } else if s == "inductive_data" || s == "InductiveData" {
        Result::Ok(LookupKind::InductiveData)
    } else {
        Result::Err(ReceiptParseErr::MalformedField { line })
    }
}

fn resolve_well_known_structured(name: &StructuredName, line: usize) -> Result<WellKnown, ReceiptParseErr> {
    for idx in 0usize..WELL_KNOWN_COUNT {
        let wk = well_known_at(idx);
        let entry = well_known_entry(&wk);
        if name.matches_kernel_name(&entry.kernel_name) {
            return Result::Ok(wk);
        }
    }
    Result::Err(ReceiptParseErr::MalformedField { line })
}

fn parse_receipt_header(obj: &JsonValue, line: usize) -> Result<ReceiptHeader, ReceiptParseErr> with Alloc {
    let schema_version = json_req_u32(obj, "schema_version", line)?;
    let checker_kind_s = json_req_str_owned(obj, "checker_kind", line)?;
    let checker_kind = parse_checker_kind_str(checker_kind_s.as_str(), line)?;
    let checker_id = json_req_str_owned(obj, "checker_id", line)?;
    let binary_sha256 = json_req_digest256(obj, "binary_sha256", line)?;
    let configuration = json_req_str_owned(obj, "configuration", line)?;

    let mut flags = Vec::<String>::new();
    let Option::Some(flags_val) = obj.get_field("flags") else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let JsonValue::Array(flag_items) = flags_val else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    for i in 0usize..flag_items.len() {
        let Option::Some(fs) = flag_items[i].as_str() else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        };
        flags.push(String::from_str(fs));
    }

    let policy_id = json_req_str_owned(obj, "policy_id", line)?;
    let policy_hash = json_req_digest256(obj, "policy_hash", line)?;
    let stack_budget_bytes = json_req_u64(obj, "stack_budget_bytes", line)?;
    let base_image_hash = json_req_digest256(obj, "base_image_hash", line)?;
    let start_image_hash = json_opt_digest256(obj, "start_image_hash", line)?;
    let start_prefix_mark = match obj.get_field("start_prefix_mark") {
        Option::Some(v) => json_as_u64_checked(v, line)?,
        Option::None => 0u64,
    };
    let end_image_hash = json_opt_digest256(obj, "end_image_hash", line)?;
    let stream_blake3 = json_req_blake3(obj, "stream_blake3", line)?;
    let mode_s = json_req_str_owned(obj, "mode", line)?;
    let mode = parse_check_mode_str(mode_s.as_str(), line)?;

    Result::Ok(ReceiptHeader {
        schema_version,
        checker_kind,
        checker_id,
        binary_sha256,
        configuration,
        flags,
        policy_id,
        policy_hash,
        stack_budget_bytes,
        base_image_hash,
        start_image_hash,
        start_prefix_mark,
        end_image_hash,
        stream_blake3,
        mode,
    })
}

fn parse_decl_receipt(obj: &JsonValue, line: usize) -> Result<DeclReceipt, ReceiptParseErr> with Alloc {
    let Option::Some(name_val) = obj.get_field("name") else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let name = parse_structured_name_json(name_val, line)?;
    let kind_s = json_req_str_owned(obj, "kind", line)?;
    let kind = parse_decl_kind_str(kind_s.as_str(), line)?;
    let checker_key = json_req_blake3(obj, "checker_key", line)?;

    let mut axioms = Vec::<StructuredName>::new();
    let Option::Some(ax_val) = obj.get_field("axioms") else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let JsonValue::Array(ax_items) = ax_val else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    for i in 0usize..ax_items.len() {
        axioms.push(parse_structured_name_json(&ax_items[i], line)?);
    }

    let mut read_set = Vec::<ReadSetEntry>::new();
    let Option::Some(rs_val) = obj.get_field("read_set") else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let JsonValue::Array(rs_items) = rs_val else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    for i in 0usize..rs_items.len() {
        let entry_obj = &rs_items[i];
        let Option::Some(cn_val) = entry_obj.get_field("const_name") else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        };
        let const_name = parse_structured_name_json(cn_val, line)?;
        let lk_s = json_req_str_owned(entry_obj, "kind", line)?;
        let lk = parse_lookup_kind_str(lk_s.as_str(), line)?;
        let Option::Some(out_val) = entry_obj.get_field("outcome") else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        };
        let outcome = if out_val.is_null() {
            ReadOutcome::Missing
        } else if let Option::Some(s) = out_val.as_str() {
            if s == "missing" || s == "Missing" {
                ReadOutcome::Missing
            } else {
                ReadOutcome::Found(parse_blake3_hex(s, line)?)
            }
        } else if let Option::Some(fv) = out_val.get_field("found") {
            let Option::Some(fs) = fv.as_str() else {
                return Result::Err(ReceiptParseErr::InvalidDigest { line });
            };
            ReadOutcome::Found(parse_blake3_hex(fs, line)?)
        } else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        };
        read_set.push(ReadSetEntry { const_name, kind: lk, outcome });
    }

    let mut fired_rules = Vec::<FiredRule>::new();
    let Option::Some(fr_val) = obj.get_field("fired_rules") else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let JsonValue::Array(fr_items) = fr_val else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    for i in 0usize..fr_items.len() {
        let fr_obj = &fr_items[i];
        let Option::Some(rn_val) = fr_obj.get_field("rule_name") else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        };
        let rule_name = parse_structured_name_json(rn_val, line)?;
        let well_known = resolve_well_known_structured(&rule_name, line)?;
        let pinned_def_hash = json_req_digest256(fr_obj, "pinned_def_hash", line)?;
        fired_rules.push(FiredRule { rule_name, well_known, pinned_def_hash });
    }

    let enter_steps = json_req_u64(obj, "enter_steps", line)?;
    Result::Ok(DeclReceipt {
        name,
        kind,
        checker_key,
        axioms,
        read_set,
        fired_rules,
        enter_steps,
    })
}

fn parse_exit_class_json(val: &JsonValue, line: usize) -> Result<SupervisedExitClass, ReceiptParseErr> {
    if let Option::Some(s) = val.as_str() {
        if s == "accepted" || s == "Accepted" {
            return Result::Ok(SupervisedExitClass::Accepted);
        } else if s == "wall_timeout" || s == "WallTimeout" || s == "timeout" {
            return Result::Ok(SupervisedExitClass::WallTimeout);
        } else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        }
    }
    if let Option::Some(v) = val.get_field("refused") {
        let code = json_as_u8_checked(v, line)?;
        return Result::Ok(SupervisedExitClass::Refused { exit_code: code });
    }
    if let Option::Some(v) = val.get_field("limit") {
        let code = json_as_u8_checked(v, line)?;
        return Result::Ok(SupervisedExitClass::Limit { exit_code: code });
    }
    if let Option::Some(v) = val.get_field("bad_input") {
        let code = json_as_u8_checked(v, line)?;
        return Result::Ok(SupervisedExitClass::BadInput { exit_code: code });
    }
    if let Option::Some(v) = val.get_field("internal") {
        let code = json_as_u8_checked(v, line)?;
        return Result::Ok(SupervisedExitClass::Internal { exit_code: code });
    }
    if let Option::Some(v) = val.get_field("stopped") {
        let sig = json_as_u8_checked(v, line)?;
        return Result::Ok(SupervisedExitClass::Stopped { stop_sig: sig });
    }
    if let Option::Some(kv) = val.get_field("killed_by_signal") {
        let Option::Some(sv) = kv.get_field("sig") else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        };
        let sig = json_as_u8_checked(sv, line)?;
        let core_dumped = match kv.get_field("core_dumped") {
            Option::Some(cv) => match cv.as_bool() {
                Option::Some(b) => b,
                Option::None => return Result::Err(ReceiptParseErr::MalformedField { line }),
            },
            Option::None => false,
        };
        return Result::Ok(SupervisedExitClass::KilledBySignal { sig, core_dumped });
    }
    Result::Err(ReceiptParseErr::MalformedField { line })
}

fn parse_receipt_verdict(obj: &JsonValue, line: usize) -> Result<ReceiptVerdict, ReceiptParseErr> {
    let Option::Some(ec_val) = obj.get_field("exit_class") else {
        return Result::Err(ReceiptParseErr::MalformedField { line });
    };
    let exit_class = parse_exit_class_json(ec_val, line)?;
    let raw_wait_status = json_req_u32(obj, "raw_wait_status", line)?;
    let verified_declarations = json_req_u64(obj, "verified_declarations", line)?;
    let unsafe_or_partial_observed = json_req_u64(obj, "unsafe_or_partial_observed", line)?;
    let wall_elapsed_ms = json_req_u64(obj, "wall_elapsed_ms", line)?;
    Result::Ok(ReceiptVerdict {
        exit_class,
        raw_wait_status,
        verified_declarations,
        unsafe_or_partial_observed,
        wall_elapsed_ms,
    })
}

/// Parses a checker receipt NDJSON stream (`header` line, per-declaration lines, and `verdict` line)
/// using `std::tools::json::NdjsonReader`.
pub fn parse_receipt_ndjson(bytes: &[u8]) -> (r: Result<Receipt, ReceiptParseErr>) with Alloc + div
    ensures bytes.len() == 0usize ==> match r {
        Result::Err(ReceiptParseErr::EmptyStream) => true,
        _ => false,
    }
{
    if bytes.is_empty() {
        return Result::Err(ReceiptParseErr::EmptyStream);
    }
    let mut reader = NdjsonReader::new(bytes);
    let Option::Some(first) = reader.next_value() else {
        return Result::Err(ReceiptParseErr::EmptyStream);
    };
    let header_line = reader.line_no();
    let header_val: JsonValue = match first {
        Result::Ok(v) => v,
        Result::Err(e) => return Result::Err(ReceiptParseErr::Json(e)),
    };
    let Option::Some(hdr_obj) = header_val.get_field("header") else {
        return Result::Err(ReceiptParseErr::MissingHeader);
    };
    let header = parse_receipt_header(hdr_obj, header_line)?;

    let mut decls = Vec::<DeclReceipt>::new();
    let mut verdict: Option<ReceiptVerdict> = Option::None;

    while let Option::Some(next_rec) = reader.next_value() {
        let line = reader.line_no();
        let val = match next_rec {
            Result::Ok(v) => v,
            Result::Err(e) => return Result::Err(ReceiptParseErr::Json(e)),
        };
        if verdict.is_some() {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        }
        if let Option::Some(decl_obj) = val.get_field("decl") {
            decls.push(parse_decl_receipt(decl_obj, line)?);
        } else if let Option::Some(verdict_obj) = val.get_field("verdict") {
            verdict = Option::Some(parse_receipt_verdict(verdict_obj, line)?);
        } else {
            return Result::Err(ReceiptParseErr::MalformedField { line });
        }
    }

    let Option::Some(final_verdict) = verdict else {
        return Result::Err(ReceiptParseErr::MissingVerdict);
    };
    Result::Ok(Receipt {
        header,
        decls,
        verdict: final_verdict,
    })
}

/// Validates every security, policy, supervision, structured-name axiom, and key-agreement
/// invariant of `receipt` against `expect` and `expected_merkle_keys` (keyed by canonical
/// structured-name digest -> `term/merkle` declaration key).
pub fn validate_receipt(
    receipt: &Receipt,
    expect: &GateExpectation,
    expected_merkle_keys: &HashMap<Digest, Digest>,
    expected_decl_count: u64,
) -> (r: Result<ValidatedReceipt, ReceiptReject>) with Alloc
    ensures match r {
        Result::Ok(v) => expect.gate != GateKind::Release
            && receipt_satisfies_gate(v.mode, expect.gate)
            && digest256_eq(&v.binary_sha256, &expect.pin.expected_sha256)
            && v.verified_declarations == expected_decl_count,
        Result::Err(_) => true,
    }
{
    if expect.gate == GateKind::Release {
        return Result::Err(ReceiptReject::ReleaseForbidsReceipts);
    }
    if !receipt_satisfies_gate(receipt.header.mode, expect.gate) {
        return Result::Err(ReceiptReject::ModeDisallowedForGate {
            mode: receipt.header.mode,
            gate: expect.gate,
        });
    }
    if (expect.gate == GateKind::PerCommit || expect.gate == GateKind::Nightly)
        && !expect.pin.counts_for_gates
    {
        return Result::Err(ReceiptReject::PinDisallowedForGate);
    }
    if receipt.header.schema_version != RECEIPT_SCHEMA_VERSION {
        return Result::Err(ReceiptReject::UnsupportedSchemaVersion {
            found: receipt.header.schema_version,
        });
    }
    if !digest256_eq(&receipt.header.binary_sha256, &expect.pin.expected_sha256) {
        return Result::Err(ReceiptReject::BinaryHashMismatch {
            actual: Digest256 {
                w0: receipt.header.binary_sha256.w0,
                w1: receipt.header.binary_sha256.w1,
                w2: receipt.header.binary_sha256.w2,
                w3: receipt.header.binary_sha256.w3,
            },
        });
    }
    if receipt.header.policy_id.as_str() != STRICT_POLICY_ID
        || !digest256_eq(&receipt.header.policy_hash, &expect.expected_policy_hash)
    {
        return Result::Err(ReceiptReject::PolicyMismatch);
    }
    if receipt.header.stack_budget_bytes < REQUIRED_STACK_BUDGET_BYTES {
        return Result::Err(ReceiptReject::StackBudgetTooSmall {
            found_bytes: receipt.header.stack_budget_bytes,
        });
    }
    if !digest256_eq(&receipt.header.base_image_hash, &expect.expected_base_image_hash) {
        return Result::Err(ReceiptReject::ImageHashMismatch);
    }
    let start_ok = match (&receipt.header.start_image_hash, &expect.expected_start_image_hash) {
        (Option::None, Option::None) => receipt.header.start_prefix_mark == 0u64,
        (Option::Some(a), Option::Some(b)) => digest256_eq(a, b),
        _ => false,
    };
    if !start_ok {
        return Result::Err(ReceiptReject::ImageHashMismatch);
    }
    if !exit_class_is_accepted(&receipt.verdict.exit_class) {
        return Result::Err(ReceiptReject::NotAccepted {
            exit_class: receipt.verdict.exit_class.copy(),
        });
    }
    match decode_wait_status(receipt.verdict.raw_wait_status) {
        WaitStatus::Exited(0u8) => {}
        _ => {
            return Result::Err(ReceiptReject::RawWaitStatusSignaled {
                raw_wait_status: receipt.verdict.raw_wait_status,
            });
        }
    }
    if receipt.verdict.unsafe_or_partial_observed != 0u64 {
        return Result::Err(ReceiptReject::UnsafeOrPartialObserved {
            count: receipt.verdict.unsafe_or_partial_observed,
        });
    }
    if receipt.verdict.verified_declarations != expected_decl_count
        || (receipt.decls.len() as u64) != expected_decl_count
    {
        return Result::Err(ReceiptReject::DeclarationCountMismatch {
            expected: expected_decl_count,
            found: receipt.verdict.verified_declarations,
        });
    }

    let mut total_steps: u64 = 0u64;
    let mut seen_decls = HashMap::<Digest, bool>::new();
    for i in 0usize..receipt.decls.len() {
        let d = &receipt.decls[i];
        if expect.is_unit_receipt && d.kind == ReceiptDeclKind::Axiom {
            return Result::Err(ReceiptReject::UnitDeclaredAxiom { decl_index: i });
        }
        if !check_structured_axioms(d.axioms.as_slice()) {
            return Result::Err(ReceiptReject::UnpermittedAxiom { decl_index: i });
        }
        let name_digest = d.name.canonical_digest();
        if seen_decls.contains_key(&name_digest) {
            return Result::Err(ReceiptReject::UnexpectedDeclaration { decl_index: i });
        }
        let Option::Some(expected_key) = expected_merkle_keys.get(&name_digest) else {
            return Result::Err(ReceiptReject::UnexpectedDeclaration { decl_index: i });
        };
        if !check_receipt_key_match(expected_key, &d.checker_key) {
            return Result::Err(ReceiptReject::CheckerKeyMismatch {
                decl_index: i,
                expected_merkle_key: expected_key.copy(),
                checker_key: d.checker_key.copy(),
            });
        }
        let _ = seen_decls.insert(name_digest, true);
        for r_idx in 0usize..d.fired_rules.len() {
            if !check_fired_rule_pin(&d.fired_rules[r_idx]) {
                return Result::Err(ReceiptReject::FiredRuleHashMismatch {
                    decl_index: i,
                    rule_index: r_idx,
                });
            }
        }
        total_steps = total_steps.saturating_add(d.enter_steps);
    }

    Result::Ok(ValidatedReceipt {
        binary_sha256: Digest256 {
            w0: receipt.header.binary_sha256.w0,
            w1: receipt.header.binary_sha256.w1,
            w2: receipt.header.binary_sha256.w2,
            w3: receipt.header.binary_sha256.w3,
        },
        stream_blake3: receipt.header.stream_blake3.copy(),
        verified_declarations: receipt.verdict.verified_declarations,
        total_enter_steps: total_steps,
        mode: receipt.header.mode,
    })
}

/// Checks whether a cached `DeclReceipt` is a valid hit against the current environment (`kc`).
///
/// Re-verifies every entry in `decl.read_set` (including `ReadOutcome::Missing` lookups, so adding
/// a previously absent constant or modifying a lazy-delta body invalidates the hit) and every
/// fired name-keyed rule against the pinned definition hashes.
pub fn verify_read_set_hit<F: Fn(&StructuredName, LookupKind) -> ReadOutcome>(
    decl: &DeclReceipt,
    probe: &F,
) -> (r: Result<(), ReadSetMiss>)
    requires forall i in 0usize..decl.read_set.len() {
        probe.requires(&decl.read_set[i].const_name, decl.read_set[i].kind)
    }
    ensures match r {
        Result::Ok(()) | Result::Err(_) => true,
    }
{
    for i in 0usize..decl.read_set.len() {
        let entry = &decl.read_set[i];
        let current = probe(&entry.const_name, entry.kind);
        if current != entry.outcome {
            return Result::Err(ReadSetMiss::EntryChanged { entry_index: i });
        }
    }
    for j in 0usize..decl.fired_rules.len() {
        if !check_fired_rule_pin(&decl.fired_rules[j]) {
            return Result::Err(ReadSetMiss::FiredRuleChanged { rule_index: j });
        }
    }
    Result::Ok(())
}

// ---- Ghost specifications & laws --------------------------------------------------------------------

/// Release builds never accept any cached receipt, regardless of execution mode.
#[simp]
pub law release_never_accepts_receipt(mode: CheckMode)
    ensures !receipt_satisfies_gate(mode, GateKind::Release)
    by crush([receipt_satisfies_gate]);

/// Resident-server receipts never satisfy per-commit or nightly gates (`identity.toml`).
#[simp]
pub law resident_never_satisfies_counted_gates()
    ensures !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::PerCommit)
        && !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::Nightly)
    by crush([receipt_satisfies_gate]);

/// Stage 2 in-process dev checks never satisfy any gate tier.
#[simp]
pub law in_process_dev_never_satisfies_any_gate(gate: GateKind)
    ensures !receipt_satisfies_gate(CheckMode::InProcessDev, gate)
    by crush([receipt_satisfies_gate]);

/// Any divergence between `term/merkle`'s expected key and the checker's key fails matching.
#[simp]
pub law receipt_key_mismatch_rejected(expected: Digest, actual: Digest)
    requires expected != actual
    ensures !check_receipt_key_match(&expected, &actual)
    by crush([check_receipt_key_match, Digest::eq_spec]);

/// A `SIGABRT` death (`raw == 0x0006` or `0x0086`, exit byte `0`) is never classified `Accepted`.
#[simp]
pub law sigabrt_receipt_never_accepted(kind: CheckerKind, stderr: &[u8])
    ensures !exit_class_is_accepted(&classify_supervised_exit(&kind, 0x0006u32, false, stderr))
        && !exit_class_is_accepted(&classify_supervised_exit(&kind, 0x0086u32, false, stderr))
        && classify_supervised_exit(&kind, 0x0006u32, false, stderr)
            == (SupervisedExitClass::KilledBySignal { sig: SIG_ABRT, core_dumped: false })
    by crush([classify_supervised_exit, exit_class_is_accepted, decode_wait_status]);
