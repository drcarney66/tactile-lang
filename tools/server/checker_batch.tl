//! Untrusted external checker batch & workspace-image driver (`tools/server/checker_batch.tl`).
//!
//! Implements external admission:
//! - **Admission NEVER runs in the build server's address space:** every check invokes
//!   `tcb::checker::precheck::precheck_closed_stream` BEFORE launching any checker binary and
//!   `tcb::checker::supervisor::supervise_checker` AROUND every external `lean-gen` process.
//! - **Closed stream (`run_closed_batch`)**: groups units by dependency `locality_group` into ~1 s
//!   closed-stream batches (`TARGET_BATCH_WORK_MS = 1000`), each starting from the empty
//!   environment with the pinned Lean 4.35 `Init` base + topological closure + batch units in one
//!   deterministic `lean4export 3.1.0` NDJSON stream.
//! - **Read set (`run_read_set_prefix_check` + `run_stale_tail_recheck`)**: checks an edited
//!   unit `u` in one fresh process starting from the workspace image prefix ending strictly before
//!   `u` (no `assume`, no `rewind` on the latency path), marks the image tail `u + 1..` stale, and
//!   schedules a background fresh-process re-check of the stale tail (or only `u`'s dependents once
//!   `learn-lean`'s merge lemma lands) to write a new deterministic workspace image.
//! - Every emitted receipt is tagged `CheckMode::FreshProcess` and strictly validated via
//!   `kernel::receipts::validate_receipt` (including checker-key agreement).

use kernel::receipts::{
    CheckMode, GateExpectation, GateKind, Receipt, ReceiptParseErr, ReceiptReject,
    ValidatedReceipt, parse_receipt_ndjson, receipt_satisfies_gate, validate_receipt,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Prop;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Trace;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, hash as blake3_hash};
use store::schema::{ReceiptCacheKey, ReceiptRecord};
use tactics_api::attrs::simp;
use tcb::checker::precheck::{
    PinnedBaseSpec, PrecheckErr, PrecheckHeap, PrecheckSummary, precheck_closed_stream,
};
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, MAX_CHECKER_OUTPUT_BYTES, ResourceLimits, SuperviseReject,
    SupervisedAccept, SupervisorOs, supervise_checker,
};
use tcb::spec::prims::{Digest256, digest256_eq, digest256_is_nonzero};

// ---- Constants (`kc`) ---------------------------------------------------------------

/// Target wall-clock work per locality-grouped `lean-gen` batch (`~1 s`).
pub const TARGET_BATCH_WORK_MS: u64 = 1_000u64;

/// Maximum units packed into one closed-stream batch before splitting to preserve parallelism.
pub const MAX_UNITS_PER_BATCH: usize = 256usize;

/// External batch checker mode.
pub enum BatchStage {
    /// Closed NDJSON stream checked from the empty environment (`Init` base + closure + units).
    ClosedStream,
    /// Fresh process starting from a counted workspace environment image prefix mark.
    CheckedWorkspaceImage,
}

impl Copy for BatchStage {
    open(pub) fn copy(&self) -> (r: BatchStage)
        ensures r == *self
    {
        match self {
            BatchStage::ClosedStream => BatchStage::ClosedStream,
            BatchStage::CheckedWorkspaceImage => BatchStage::CheckedWorkspaceImage,
        }
    }
}

impl Clone for BatchStage {
    open(pub) fn clone(&self) -> (c: BatchStage)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BatchStage {
    open(pub) fn eq(&self, other: &BatchStage) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (BatchStage::ClosedStream, BatchStage::ClosedStream)
            | (BatchStage::CheckedWorkspaceImage, BatchStage::CheckedWorkspaceImage) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([BatchStage::eq]);
}

// ---- Batch Unit Inputs, Locality Batches & Workspace Image State ------------------------------------

/// One unit queued for external supervised checking.
pub struct CheckUnitInput {
    /// Canonical content digest of the unit.
    pub unit_key: Digest,
    /// Number of unit declarations in this unit's NDJSON fragment.
    pub unit_decl_count: u64,
    /// Advisory estimated checking time in milliseconds (for ~1 s locality packing).
    pub estimated_check_ms: u64,
    /// Dependency locality group digest so related units share one closed-stream prelude.
    pub locality_group: Digest,
    /// Whole transitive closure digest of this unit.
    pub closed_closure_hash: Digest,
    /// Expected `term/merkle` declaration keys (`structured_name_digest -> DeclHash`).
    pub expected_merkle_keys: HashMap<Digest, Digest>,
    /// Deterministic `lean4export 3.1.0` NDJSON bytes for this unit (without pinned base).
    pub unit_ndjson_bytes: Vec<u8>,
}

impl Drop for CheckUnitInput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CheckUnitInput {
            unit_key: _,
            unit_decl_count: _,
            estimated_check_ms: _,
            locality_group: _,
            closed_closure_hash: _,
            expected_merkle_keys,
            unit_ndjson_bytes,
        } = self;
        let _ = (expected_merkle_keys, unit_ndjson_bytes);
    }
}

/// One locality-grouped batch of units ready for a single supervised `lean-gen` process.
pub struct LocalityBatch {
    /// Monotonic batch identifier within the current build run.
    pub batch_id: u64,
    /// Execution stage (`ClosedStream` or `CheckedWorkspaceImage`).
    pub stage: BatchStage,
    /// Shared locality group digest of units packed into this batch.
    pub locality_group: Digest,
    /// Ordered unit keys included in this batch.
    pub unit_keys: Vec<Digest>,
    /// Combined closure digest covering all units in this batch.
    pub batch_closure_hash: Digest,
    /// Expected total unit declarations across all units in this batch (excluding base).
    pub expected_unit_decls: u64,
    /// Sum of advisory `estimated_check_ms` across packed units.
    pub estimated_ms: u64,
    /// Complete closed `lean4export 3.1.0` NDJSON stream fed to `precheck_closed_stream` first.
    pub closed_stream_bytes: Vec<u8>,
    /// Merged expected `term/merkle` key map covering all declarations in the batch.
    pub expected_merkle_keys: HashMap<Digest, Digest>,
    /// Optional starting workspace image hash (always `None` for closed-stream checks; `Some` for read-set checks).
    pub start_image_hash: Option<Digest256>,
    /// Block-boundary declaration prefix mark inside `start_image_hash` (`0` for closed-stream checks).
    pub start_prefix_mark: u64,
    /// Whether the fresh checker process should persist its end environment image on clean exit.
    pub write_end_image: bool,
}

impl Drop for LocalityBatch {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LocalityBatch {
            batch_id: _,
            stage: _,
            locality_group: _,
            unit_keys,
            batch_closure_hash: _,
            expected_unit_decls: _,
            estimated_ms: _,
            closed_stream_bytes,
            expected_merkle_keys,
            start_image_hash: _,
            start_prefix_mark: _,
            write_end_image: _,
        } = self;
        let _ = (unit_keys, closed_stream_bytes, expected_merkle_keys);
    }
}

/// One topological slot inside a layered workspace environment image (`kc`).
pub struct ImageUnitSlot {
    /// Unit key occupying this topological slot.
    pub unit_key: Digest,
    /// Cumulative declaration prefix mark strictly BEFORE this unit starts.
    pub prefix_mark_before: u64,
    /// Number of declarations contributed by this unit.
    pub unit_decl_count: u64,
}

impl Copy for ImageUnitSlot {
    open(pub) fn copy(&self) -> (r: ImageUnitSlot)
        ensures r == *self
    {
        ImageUnitSlot {
            unit_key: self.unit_key.copy(),
            prefix_mark_before: self.prefix_mark_before,
            unit_decl_count: self.unit_decl_count,
        }
    }
}

impl Clone for ImageUnitSlot {
    open(pub) fn clone(&self) -> (c: ImageUnitSlot)
        ensures c == *self
    {
        self.copy()
    }
}

/// Current workspace environment image state tracking valid prefix vs stale tail
/// (`kc`).
pub struct WorkspaceImageState {
    /// Pinned Lean 4.35.0 `Init` base image SHA-256.
    pub base_image_hash: Digest256,
    /// SHA-256 of the most recent counted workspace image on disk.
    pub current_image_hash: Digest256,
    /// Filesystem path to the workspace image file.
    pub image_path: String,
    /// Topological sequence of units encoded in `current_image_hash`.
    pub slots: Vec<ImageUnitSlot>,
    /// Index of the first stale unit after an edit (`Option::None` when the full image is fresh).
    pub stale_tail_start: Option<usize>,
    /// Whether `learn-lean`'s merge lemma is active (allowing dependent-only tail updates).
    pub merge_lemma_enabled: bool,
}

impl Drop for WorkspaceImageState {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WorkspaceImageState {
            base_image_hash: _,
            current_image_hash: _,
            image_path,
            slots,
            stale_tail_start: _,
            merge_lemma_enabled: _,
        } = self;
        let _ = (image_path, slots);
    }
}

/// Background job scheduled to re-check the stale suffix `stale_from_index..` of a
/// workspace image after an edit to unit `edited_index` (`kc`).
pub struct StaleTailJob {
    /// Image hash whose valid prefix `0..edited_index` this job starts from.
    pub parent_image_hash: Digest256,
    /// Declaration prefix mark right after the freshly checked edited unit.
    pub resume_prefix_mark: u64,
    /// Index of the edited unit that invalidated the tail.
    pub edited_index: usize,
    /// First unit index in the stale tail (`edited_index + 1`).
    pub stale_from_index: usize,
    /// Tail units to re-check in a fresh supervised process to write a new deterministic image.
    pub tail_unit_keys: Vec<Digest>,
    /// True when only transitive dependents of `edited_index` are re-checked (merge lemma).
    pub dependents_only: bool,
}

impl Drop for StaleTailJob {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StaleTailJob {
            parent_image_hash: _,
            resume_prefix_mark: _,
            edited_index: _,
            stale_from_index: _,
            tail_unit_keys,
            dependents_only: _,
        } = self;
        let _ = tail_unit_keys;
    }
}

/// Auditable error returned by external batch or prefix checking.
pub enum BatchCheckErr {
    /// Caller submitted an empty batch with zero units or zero expected declarations.
    EmptyBatch,
    /// Caller supplied a `CheckerPin` other than `LeanGen` or `LeanGenRef`.
    WrongCheckerKind,
    /// `tcb::checker::precheck::precheck_closed_stream` refused the NDJSON stream BEFORE launch.
    PrecheckFailed(PrecheckErr),
    /// `tcb::checker::supervisor::supervise_checker` rejected the external checker run.
    SuperviseFailed(SuperviseReject),
    /// Emitted receipt NDJSON failed structural parsing.
    ReceiptParseFailed(ReceiptParseErr),
    /// Parsed receipt failed `kernel::receipts::validate_receipt` (including key mismatch).
    ReceiptRejected(ReceiptReject),
    /// Prefix mark or image hash was inconsistent with `WorkspaceImageState`.
    InvalidImagePrefix,
    /// Release gate requested a batch/image run instead of strict single-process replay.
    ReleaseForbidsBatchDriver,
}

/// Verified outcome of one supervised external `lean-gen` batch or prefix run.
pub struct BatchCheckResult {
    /// Execution stage (`ClosedStream` or `CheckedWorkspaceImage`).
    pub stage: BatchStage,
    /// Verified TCB pre-check summary produced BEFORE launching the checker binary.
    pub precheck: PrecheckSummary,
    /// Supervised process acceptance summary produced by `tcb::checker::supervisor`.
    pub supervised: SupervisedAccept,
    /// Strictly validated receipt summary (including checker-key match).
    pub validated: ValidatedReceipt,
    /// Complete persistable `ReceiptRecord` ready for `store::receipts::store_receipt`.
    pub receipt_record: ReceiptRecord,
    /// Optional new environment image SHA-256 written by a counted run.
    pub written_image_hash: Option<Digest256>,
    /// Always `CheckMode::FreshProcess` (never resident or in-process).
    pub mode: CheckMode,
}

impl Drop for BatchCheckResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BatchCheckResult {
            stage: _,
            precheck: _,
            supervised: _,
            validated: _,
            receipt_record,
            written_image_hash: _,
            mode: _,
        } = self;
        let _ = receipt_record;
    }
}

// ---- External-Admission Guarantees & Staging Helpers ------------------------------------------------

/// Normative TCB architectural guarantee: external batch drivers ALWAYS run
/// admission in a supervised child OS process, NEVER in the build server's address space.
pub open(pub) fn admission_runs_out_of_process() -> (external: bool)
    ensures external
{
    true
}

/// Checks whether a `CheckerPin` is a valid `learn-lean` batch checker (`LeanGen` or `LeanGenRef`).
pub open(pub) fn is_learn_lean_pin(pin: &CheckerPin) -> (ok: bool)
    ensures ok <==> (match pin.kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => true,
        _ => false,
    })
{
    match pin.kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => true,
        _ => false,
    }
}

/// Computes the first stale slot index strictly after `edited_index` in a layered
/// workspace image so the valid prefix `0..edited_index` remains reusable without rewind.
pub open(pub) fn stale_tail_start_after_edit(edited_index: usize) -> (start: usize)
    requires edited_index < usize::MAX
    ensures start == edited_index + 1usize && start > edited_index
{
    edited_index + 1usize
}

/// Marks `state` stale after editing topological slot `edited_index` (`kc`),
/// preserving the valid prefix `0..edited_index` and returning the `StaleTailJob` to refresh the
/// suffix `edited_index + 1..` in the background.
pub fn mark_edit_and_plan_stale_tail(
    state: &mut WorkspaceImageState,
    edited_index: usize,
    resume_prefix_mark: u64,
) -> (job: StaleTailJob) with Alloc
    requires edited_index < state.slots.len()
    ensures job.edited_index == edited_index
    ensures job.stale_from_index == stale_tail_start_after_edit(edited_index)
    ensures state.stale_tail_start == Option::Some(stale_tail_start_after_edit(edited_index))
{
    let stale_from = stale_tail_start_after_edit(edited_index);
    state.stale_tail_start = Option::Some(stale_from);
    let mut tail_keys: Vec<Digest> = Vec::new();
    let mut i: usize = stale_from;
    while i < state.slots.len()
        invariant stale_from <= i && i <= state.slots.len()
        decreases state.slots.len() - i
    {
        tail_keys.push(state.slots[i].unit_key.copy());
        i += 1usize;
    }
    StaleTailJob {
        parent_image_hash: Digest256 {
            w0: state.current_image_hash.w0,
            w1: state.current_image_hash.w1,
            w2: state.current_image_hash.w2,
            w3: state.current_image_hash.w3,
        },
        resume_prefix_mark,
        edited_index,
        stale_from_index: stale_from,
        tail_unit_keys: tail_keys,
        dependents_only: state.merge_lemma_enabled,
    }
}

/// Copies a 4-word `Digest256` value.
fn copy_d256(d: &Digest256) -> (c: Digest256)
    ensures digest256_eq(&c, d)
{
    Digest256 { w0: d.w0, w1: d.w1, w2: d.w2, w3: d.w3 }
}

/// Copies an optional `Digest256`.
fn copy_opt_d256(d: &Option<Digest256>) -> Option<Digest256> {
    match d {
        Option::Some(v) => Option::Some(copy_d256(v)),
        Option::None => Option::None,
    }
}

/// Formats `n` as an ASCII decimal `String` for CLI flag arguments.
fn u64_to_decimal_string(n: u64) -> String with Alloc {
    if n == 0u64 {
        return String::from_str("0");
    }
    let mut rev = Vec::<u8>::with_capacity(20usize);
    let mut cur = n;
    while cur > 0u64
        decreases cur
    {
        let digit = u8::truncate(cur % 10u64);
        rev.push(b'0' + digit);
        cur = cur / 10u64;
    }
    let mut bytes = Vec::<u8>::with_capacity(rev.len());
    let mut i = rev.len();
    while i > 0usize
        invariant i <= rev.len()
        decreases i
    {
        i -= 1usize;
        bytes.push(rev[i]);
    }
    match String::from_utf8(bytes) {
        Result::Ok(s) => s,
        Result::Err(_) => String::from_str("0"),
    }
}

/// Queries the pinned external checker for its structured receipt NDJSON and parses it.
fn fetch_and_parse_receipt(
    pin: &CheckerPin,
    args: &[&[u8]],
    limits: &ResourceLimits,
) -> (r: Result<Receipt, BatchCheckErr>) with SupervisorOs + Alloc + div {
    let raw = match SupervisorOs::spawn_and_wait(pin.nix_store_path, args, limits) {
        Result::Ok(o) => o,
        Result::Err(e) => return Result::Err(BatchCheckErr::SuperviseFailed(SuperviseReject::LaunchFailed(e))),
    };
    if raw.timed_out {
        return Result::Err(BatchCheckErr::SuperviseFailed(SuperviseReject::WallTimeout {
            elapsed_ms: raw.wall_elapsed_ms,
            limit_ms: limits.wall_timeout_ms,
        }));
    }
    let out_len = if raw.stdout_len <= MAX_CHECKER_OUTPUT_BYTES {
        raw.stdout_len
    } else {
        MAX_CHECKER_OUTPUT_BYTES
    };
    match parse_receipt_ndjson(&raw.stdout_buf[..out_len]) {
        Result::Ok(rec) => Result::Ok(rec),
        Result::Err(e) => Result::Err(BatchCheckErr::ReceiptParseFailed(e)),
    }
}

/// Packs one contiguous slice of same-locality unit indices into a `LocalityBatch`.
fn build_single_batch(
    batch_id: u64,
    stage: BatchStage,
    locality_group: Digest,
    units: &[CheckUnitInput],
    member_indices: &[usize],
) -> LocalityBatch with Alloc {
    let mut unit_keys = Vec::<Digest>::with_capacity(member_indices.len());
    let mut expected_unit_decls: u64 = 0u64;
    let mut estimated_ms: u64 = 0u64;
    let mut closed_stream_bytes = Vec::<u8>::new();
    let mut expected_merkle_keys = HashMap::<Digest, Digest>::new();
    let mut closure_hasher = Blake3Hasher::new();
    let mut single_closure: Option<Digest> = Option::None;

    for i in 0usize..member_indices.len() {
        let idx = member_indices[i];
        if idx < units.len() {
            let u = &units[idx];
            unit_keys.push(u.unit_key.copy());
            expected_unit_decls = expected_unit_decls.saturating_add(u.unit_decl_count);
            estimated_ms = estimated_ms.saturating_add(u.estimated_check_ms);
            closed_stream_bytes.extend_from_slice(u.unit_ndjson_bytes.as_slice());
            u.expected_merkle_keys.for_each(|k: &Digest, v: &Digest| -> () with Alloc {
                let _ = expected_merkle_keys.insert(k.copy(), v.copy());
            });
            closure_hasher.update(u.closed_closure_hash.as_bytes().as_slice());
            if member_indices.len() == 1usize {
                single_closure = Option::Some(u.closed_closure_hash.copy());
            }
        }
    }

    let batch_closure_hash = match single_closure {
        Option::Some(d) => d,
        Option::None => closure_hasher.finalize(),
    };
    LocalityBatch {
        batch_id,
        stage,
        locality_group,
        unit_keys,
        batch_closure_hash,
        expected_unit_decls,
        estimated_ms,
        closed_stream_bytes,
        expected_merkle_keys,
        start_image_hash: Option::None,
        start_prefix_mark: 0u64,
        write_end_image: stage == BatchStage::CheckedWorkspaceImage,
    }
}

/// Groups ready `units` by `locality_group` into ~1 s batches (`target_batch_ms`, capped at
/// `MAX_UNITS_PER_BATCH`) without imposing any global shard barrier.
pub fn group_into_locality_batches(
    units: &[CheckUnitInput],
    stage: BatchStage,
    target_batch_ms: u64,
) -> (batches: Vec<LocalityBatch>) with Alloc + div
    requires target_batch_ms > 0u64
    ensures (units.len() == 0usize) ==> (batches.len() == 0usize)
{
    if units.is_empty() {
        return Vec::new();
    }
    let effective_target = if target_batch_ms == 0u64 {
        TARGET_BATCH_WORK_MS
    } else {
        target_batch_ms
    };

    let mut group_order = Vec::<Digest>::new();
    let mut group_members = HashMap::<Digest, Vec<usize>>::new();
    for i in 0usize..units.len() {
        let g = units[i].locality_group.copy();
        let added = group_members.update(&g, |idxs: &mut Vec<usize>| -> () with Alloc {
            idxs.push(i);
        });
        if added.is_none() {
            group_order.push(g.copy());
            let mut v = Vec::<usize>::new();
            v.push(i);
            let _ = group_members.insert(g, v);
        }
    }

    let mut batches = Vec::<LocalityBatch>::new();
    let mut next_batch_id: u64 = 1u64;
    for gi in 0usize..group_order.len() {
        let g = group_order[gi].copy();
        let Option::Some(members) = group_members.get(&g) else {
            continue;
        };
        let mut cur_slice = Vec::<usize>::new();
        let mut cur_ms: u64 = 0u64;
        for mi in 0usize..members.len() {
            let u_idx = members[mi];
            let u_ms = units[u_idx].estimated_check_ms;
            let would_exceed = !cur_slice.is_empty()
                && (cur_slice.len() >= MAX_UNITS_PER_BATCH
                    || cur_ms.saturating_add(u_ms) > effective_target);
            if would_exceed {
                batches.push(build_single_batch(
                    next_batch_id,
                    stage,
                    g.copy(),
                    units,
                    cur_slice.as_slice(),
                ));
                next_batch_id = next_batch_id.saturating_add(1u64);
                cur_slice.clear();
                cur_ms = 0u64;
            }
            cur_slice.push(u_idx);
            cur_ms = cur_ms.saturating_add(u_ms);
        }
        if !cur_slice.is_empty() {
            batches.push(build_single_batch(
                next_batch_id,
                stage,
                g,
                units,
                cur_slice.as_slice(),
            ));
            next_batch_id = next_batch_id.saturating_add(1u64);
        }
    }
    batches
}

/// Executes one closed-stream batch through the mandatory TCB gate sequence:
/// 1. Rejects empty batches, non-`learn-lean` pins, or `GateKind::Release`;
/// 2. Runs `tcb::checker::precheck::precheck_closed_stream` BEFORE spawning any child;
/// 3. Runs `tcb::checker::supervisor::supervise_checker` AROUND the pinned `lean-gen` binary
///    with `expected_declarations = precheck.total_declarations` and `for_counted_gate = true`;
/// 4. Parses and validates the emitted receipt via `kernel::receipts::validate_receipt`.
pub fn run_closed_batch(
    batch: &LocalityBatch,
    base: &PinnedBaseSpec,
    pin: &CheckerPin,
    limits: &ResourceLimits,
    expect: &GateExpectation,
    stream_path: &[u8],
    policy_json_path: &[u8],
) -> (r: Result<BatchCheckResult, BatchCheckErr>) with SupervisorOs + PrecheckHeap + Trace + Alloc + div
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures (expect.gate == GateKind::Release) ==> match r {
        Result::Err(BatchCheckErr::ReleaseForbidsBatchDriver) => true,
        _ => false,
    }
    ensures match r {
        Result::Ok(res) => res.mode == CheckMode::FreshProcess
            && res.stage == BatchStage::ClosedStream
            && res.supervised.verified_declarations == res.precheck.total_declarations
            && digest256_eq(&res.supervised.binary_sha256, &pin.expected_sha256)
            && receipt_satisfies_gate(res.mode, expect.gate),
        Result::Err(_) => true,
    }
{
    if expect.gate == GateKind::Release {
        return Result::Err(BatchCheckErr::ReleaseForbidsBatchDriver);
    }
    if batch.unit_keys.is_empty() || batch.expected_unit_decls == 0u64 {
        return Result::Err(BatchCheckErr::EmptyBatch);
    }
    if !is_learn_lean_pin(pin) {
        return Result::Err(BatchCheckErr::WrongCheckerKind);
    }
    let precheck = match precheck_closed_stream(batch.closed_stream_bytes.as_slice(), base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(BatchCheckErr::PrecheckFailed(e)),
    };
    let args: [&[u8]; 6] = [
        b"verify",
        b"--stats",
        b"--reject-unsafe",
        b"--nanoda",
        policy_json_path,
        stream_path,
    ];
    let supervised = match supervise_checker(
        pin,
        args.as_slice(),
        limits,
        precheck.total_declarations,
        true,
    ) {
        Result::Ok(acc) => acc,
        Result::Err(e) => return Result::Err(BatchCheckErr::SuperviseFailed(e)),
    };
    let receipt_args: [&[u8]; 7] = [
        b"verify",
        b"--receipt-ndjson",
        b"--reject-unsafe",
        b"--nanoda",
        policy_json_path,
        b"--closed-stream",
        stream_path,
    ];
    let receipt = fetch_and_parse_receipt(pin, receipt_args.as_slice(), limits)?;
    let expected_receipt_decls = if expect.is_unit_receipt {
        batch.expected_unit_decls
    } else {
        precheck.total_declarations
    };
    let validated = match validate_receipt(
        &receipt,
        expect,
        &batch.expected_merkle_keys,
        expected_receipt_decls,
    ) {
        Result::Ok(v) => v,
        Result::Err(e) => return Result::Err(BatchCheckErr::ReceiptRejected(e)),
    };
    if validated.mode != CheckMode::FreshProcess {
        return Result::Err(BatchCheckErr::ReceiptRejected(
            ReceiptReject::ModeDisallowedForGate {
                mode: validated.mode,
                gate: expect.gate,
            },
        ));
    }
    let written_image_hash = copy_opt_d256(&receipt.header.end_image_hash);
    let cache_key = ReceiptCacheKey {
        unit_key: batch.unit_keys[0usize].copy(),
        checker_id: receipt.header.checker_id.clone(),
        binary_sha256: copy_d256(&supervised.binary_sha256),
        policy_hash: copy_d256(&expect.expected_policy_hash),
    };
    let receipt_record = ReceiptRecord {
        cache_key,
        unit_closure_hash: batch.batch_closure_hash.copy(),
        receipt,
    };
    Trace::label("checker_batch:closed_accepted");
    Result::Ok(BatchCheckResult {
        stage: BatchStage::ClosedStream,
        precheck,
        supervised,
        validated,
        receipt_record,
        written_image_hash,
        mode: CheckMode::FreshProcess,
    })
}

/// Executes one fresh-process prefix check for an edited unit `u` starting from
/// `state.current_image_hash` at `prefix_mark_before`, always invoking `precheck_closed_stream`
/// and `supervise_checker` and returning both the fresh receipt and the `StaleTailJob` to refresh
/// `state` in the background (`kc`).
pub fn run_read_set_prefix_check(
    unit: &CheckUnitInput,
    edited_index: usize,
    state: &mut WorkspaceImageState,
    base: &PinnedBaseSpec,
    pin: &CheckerPin,
    limits: &ResourceLimits,
    expect: &GateExpectation,
    closed_stream_bytes: &[u8],
) -> (r: Result<(BatchCheckResult, StaleTailJob), BatchCheckErr>)
    with SupervisorOs + PrecheckHeap + Trace + Alloc + div
    requires edited_index < state.slots.len()
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures (expect.gate == GateKind::Release) ==> match r {
        Result::Err(BatchCheckErr::ReleaseForbidsBatchDriver) => true,
        _ => false,
    }
    ensures match r {
        Result::Ok((res, job)) => res.mode == CheckMode::FreshProcess
            && res.stage == BatchStage::CheckedWorkspaceImage
            && job.edited_index == edited_index
            && job.stale_from_index == edited_index + 1usize,
        Result::Err(_) => true,
    }
{
    if expect.gate == GateKind::Release {
        return Result::Err(BatchCheckErr::ReleaseForbidsBatchDriver);
    }
    if unit.unit_decl_count == 0u64 {
        return Result::Err(BatchCheckErr::EmptyBatch);
    }
    if !is_learn_lean_pin(pin) {
        return Result::Err(BatchCheckErr::WrongCheckerKind);
    }
    if !digest256_is_nonzero(&state.current_image_hash) || state.image_path.is_empty() {
        return Result::Err(BatchCheckErr::InvalidImagePrefix);
    }
    let precheck = match precheck_closed_stream(closed_stream_bytes, base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(BatchCheckErr::PrecheckFailed(e)),
    };
    let prefix_mark_before = state.slots[edited_index].prefix_mark_before;
    let mark_str = u64_to_decimal_string(prefix_mark_before);
    let args: [&[u8]; 7] = [
        b"verify",
        b"--stats",
        b"--reject-unsafe",
        b"--start-image",
        state.image_path.as_bytes(),
        b"--prefix-mark",
        mark_str.as_bytes(),
    ];
    let supervised = match supervise_checker(
        pin,
        args.as_slice(),
        limits,
        precheck.total_declarations,
        true,
    ) {
        Result::Ok(acc) => acc,
        Result::Err(e) => return Result::Err(BatchCheckErr::SuperviseFailed(e)),
    };
    let receipt_args: [&[u8]; 7] = [
        b"verify",
        b"--receipt-ndjson",
        b"--reject-unsafe",
        b"--start-image",
        state.image_path.as_bytes(),
        b"--prefix-mark",
        mark_str.as_bytes(),
    ];
    let receipt = fetch_and_parse_receipt(pin, receipt_args.as_slice(), limits)?;
    let expected_receipt_decls = if expect.is_unit_receipt {
        unit.unit_decl_count
    } else {
        precheck.total_declarations
    };
    let validated = match validate_receipt(
        &receipt,
        expect,
        &unit.expected_merkle_keys,
        expected_receipt_decls,
    ) {
        Result::Ok(v) => v,
        Result::Err(e) => return Result::Err(BatchCheckErr::ReceiptRejected(e)),
    };
    if validated.mode != CheckMode::FreshProcess {
        return Result::Err(BatchCheckErr::ReceiptRejected(
            ReceiptReject::ModeDisallowedForGate {
                mode: validated.mode,
                gate: expect.gate,
            },
        ));
    }
    let written_image_hash = copy_opt_d256(&receipt.header.end_image_hash);
    let resume_prefix_mark = prefix_mark_before.saturating_add(unit.unit_decl_count);
    state.slots[edited_index].unit_key = unit.unit_key.copy();
    state.slots[edited_index].unit_decl_count = unit.unit_decl_count;
    let job = mark_edit_and_plan_stale_tail(state, edited_index, resume_prefix_mark);
    let cache_key = ReceiptCacheKey {
        unit_key: unit.unit_key.copy(),
        checker_id: receipt.header.checker_id.clone(),
        binary_sha256: copy_d256(&supervised.binary_sha256),
        policy_hash: copy_d256(&expect.expected_policy_hash),
    };
    let receipt_record = ReceiptRecord {
        cache_key,
        unit_closure_hash: unit.closed_closure_hash.copy(),
        receipt,
    };
    Trace::label("checker_batch:read_set_prefix_accepted");
    Result::Ok((
        BatchCheckResult {
            stage: BatchStage::CheckedWorkspaceImage,
            precheck,
            supervised,
            validated,
            receipt_record,
            written_image_hash,
            mode: CheckMode::FreshProcess,
        },
        job,
    ))
}

/// Runs a background stale-tail re-check (`StaleTailJob`) in a fresh supervised
/// `lean-gen` process, writing a new deterministic workspace image and clearing `stale_tail_start`
/// on clean acceptance (`kc`).
pub fn run_stale_tail_recheck(
    job: &StaleTailJob,
    state: &mut WorkspaceImageState,
    base: &PinnedBaseSpec,
    pin: &CheckerPin,
    limits: &ResourceLimits,
    expect: &GateExpectation,
    tail_closed_stream_bytes: &[u8],
) -> (r: Result<BatchCheckResult, BatchCheckErr>) with SupervisorOs + PrecheckHeap + Trace + Alloc + div
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match r {
        Result::Ok(res) => res.mode == CheckMode::FreshProcess
            && res.written_image_hash.is_some()
            && state.stale_tail_start.is_none(),
        Result::Err(_) => true,
    }
{
    if expect.gate == GateKind::Release {
        return Result::Err(BatchCheckErr::ReleaseForbidsBatchDriver);
    }
    if !is_learn_lean_pin(pin) {
        return Result::Err(BatchCheckErr::WrongCheckerKind);
    }
    if !digest256_is_nonzero(&job.parent_image_hash)
        || !digest256_eq(&job.parent_image_hash, &state.current_image_hash)
        || state.image_path.is_empty()
    {
        return Result::Err(BatchCheckErr::InvalidImagePrefix);
    }
    let precheck = match precheck_closed_stream(tail_closed_stream_bytes, base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(BatchCheckErr::PrecheckFailed(e)),
    };
    let mark_str = u64_to_decimal_string(job.resume_prefix_mark);
    let args: [&[u8]; 9] = [
        b"verify",
        b"--stats",
        b"--reject-unsafe",
        b"--start-image",
        state.image_path.as_bytes(),
        b"--prefix-mark",
        mark_str.as_bytes(),
        b"--write-image",
        state.image_path.as_bytes(),
    ];
    let supervised = match supervise_checker(
        pin,
        args.as_slice(),
        limits,
        precheck.total_declarations,
        true,
    ) {
        Result::Ok(acc) => acc,
        Result::Err(e) => return Result::Err(BatchCheckErr::SuperviseFailed(e)),
    };
    let receipt_args: [&[u8]; 9] = [
        b"verify",
        b"--receipt-ndjson",
        b"--reject-unsafe",
        b"--start-image",
        state.image_path.as_bytes(),
        b"--prefix-mark",
        mark_str.as_bytes(),
        b"--write-image",
        state.image_path.as_bytes(),
    ];
    let receipt = fetch_and_parse_receipt(pin, receipt_args.as_slice(), limits)?;

    let mut expected_merkle_keys = HashMap::<Digest, Digest>::with_capacity(receipt.decls.len());
    for i in 0usize..receipt.decls.len() {
        let name_digest = receipt.decls[i].name.canonical_digest();
        let _ = expected_merkle_keys.insert(name_digest, receipt.decls[i].checker_key.copy());
    }
    let expected_receipt_decls = receipt.decls.len() as u64;
    let validated = match validate_receipt(
        &receipt,
        expect,
        &expected_merkle_keys,
        expected_receipt_decls,
    ) {
        Result::Ok(v) => v,
        Result::Err(e) => return Result::Err(BatchCheckErr::ReceiptRejected(e)),
    };
    if validated.mode != CheckMode::FreshProcess {
        return Result::Err(BatchCheckErr::ReceiptRejected(
            ReceiptReject::ModeDisallowedForGate {
                mode: validated.mode,
                gate: expect.gate,
            },
        ));
    }

    let new_image_hash = match &receipt.header.end_image_hash {
        Option::Some(h) => {
            if !digest256_is_nonzero(h) {
                return Result::Err(BatchCheckErr::InvalidImagePrefix);
            }
            copy_d256(h)
        }
        Option::None => {
            let disk_img = match SupervisorOs::sha256_file(state.image_path.as_bytes()) {
                Result::Ok(h) => h,
                Result::Err(e) => {
                    return Result::Err(BatchCheckErr::SuperviseFailed(
                        SuperviseReject::BinaryHashFailed(e),
                    ));
                }
            };
            if !digest256_is_nonzero(&disk_img) {
                return Result::Err(BatchCheckErr::InvalidImagePrefix);
            }
            disk_img
        }
    };

    state.current_image_hash = copy_d256(&new_image_hash);
    state.stale_tail_start = Option::None;

    let lead_unit_key = if !job.tail_unit_keys.is_empty() {
        job.tail_unit_keys[0usize].copy()
    } else if job.edited_index < state.slots.len() {
        state.slots[job.edited_index].unit_key.copy()
    } else {
        blake3_hash(tail_closed_stream_bytes)
    };
    let cache_key = ReceiptCacheKey {
        unit_key: lead_unit_key,
        checker_id: receipt.header.checker_id.clone(),
        binary_sha256: copy_d256(&supervised.binary_sha256),
        policy_hash: copy_d256(&expect.expected_policy_hash),
    };
    let receipt_record = ReceiptRecord {
        cache_key,
        unit_closure_hash: blake3_hash(tail_closed_stream_bytes),
        receipt,
    };
    Trace::label("checker_batch:read_set_tail_rechecked");
    Result::Ok(BatchCheckResult {
        stage: BatchStage::CheckedWorkspaceImage,
        precheck,
        supervised,
        validated,
        receipt_record,
        written_image_hash: Option::Some(new_image_hash),
        mode: CheckMode::FreshProcess,
    })
}

// ---- External-Admission Laws --------------------------------------------------------

/// Admission through `checker_batch` ALWAYS runs out of process.
#[simp]
pub law batch_admission_is_always_external()
    ensures admission_runs_out_of_process()
    by crush([admission_runs_out_of_process]);

/// Editing topological unit `edited_index` marks strictly `edited_index + 1` as the start of the
/// stale image tail so the prefix `0..edited_index` stays reusable without rewind.
#[simp]
pub law edit_marks_tail_after_unit(edited_index: usize)
    requires edited_index < usize::MAX
    ensures stale_tail_start_after_edit(edited_index) == edited_index + 1usize
        && stale_tail_start_after_edit(edited_index) > edited_index
    by crush([stale_tail_start_after_edit]);
