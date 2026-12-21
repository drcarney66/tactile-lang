//! CLI and sandboxed worker harness executing manifest-registered `[lints]` and `[ratchets]`
//! (`tools/lint/runner.tl`).
//!
//! L9 userland lint & ratchet runner:
//! - Loads all lint levels (`allow`, `warn`, `deny`), diagnostic-count ceilings, and numeric
//!   `[ratchets]` caps strictly from `tl.toml` — zero hardcoded ratchet caps in the runner.
//! - Runs manifest-registered `#[lint] fn(q: &Queries[, item: ItemId]) -> Vec<Diag>` and
//!   `#[metric] fn(q: &Queries) -> u64` crates inside sandboxed `WorkerKind::LintMetric` child
//!   processes (`tools::server::workers::WorkerPool`), memoizing per-item lints by stable
//!   `ItemId` across body-only edits.
//! - Enforces `--deny-warnings` (`LintRunConfig.deny_warnings`) and monotonic `[ratchets]` caps
//!   via `tools::policy::ratchets::evaluate_ratchet`:
//!   - fails the run on any error, any warning under `--deny-warnings`, or any `RatchetVerdict::Exceeded`;
//!   - passes when `actual < cap` (`RatchetVerdict::Tighten { saved }`) and emits an actionable
//!     ratchet-lowering hint instructing the author to tighten `[ratchets]` in `tl.toml`.

use door::types::{DiagSeverity, Digest};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{isize, u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::fmt::Display;
use std::os::io::OsError;
use std::tools::json::JsonValue;
use tactics_api::attrs::simp;
use tools::policy::bringup_subset::{
    bringup_subset_crate, bringup_subset_item, bringup_subset_violations,
};
use tools::policy::kernel_data_lint::{
    cost_line_backing, cost_line_backing_item, invalid_cost_lines, kernel_data_call_tree,
    kernel_data_item_check, kernel_data_violations, sim_witness_rule_citations,
    sim_witness_rule_citations_item, unmarked_rule_citations,
};
use tools::policy::ratchets::{
    RatchetSpec, RatchetVerdict, binary_size_bytes, byte_compare_predicates,
    byte_compare_predicates_count, crate_upward_edges, crate_upward_edges_count, dropped_passes,
    dropped_passes_lint, evaluate_ratchet, known_unsound_cases, lang_crate_lines, lang_key_count,
    lang_key_crate_restriction, lang_std_or_alloc_leaks, lang_std_or_alloc_leaks_count,
    linear_sig_scans, linear_sig_scans_count, main_law_waivers, main_law_waivers_lint,
    misfiled_prover_fns, misfiled_prover_fns_count, misfiled_term_fns, misfiled_term_fns_count,
    open_body, open_fns, pcb_exec_or_compiler_leaks, pcb_exec_or_compiler_leaks_count,
    prelude_shadowing, pure_prover_lowering_calls, pure_prover_lowering_calls_count,
    pure_prover_source_leaks, pure_prover_source_leaks_count, residual_check_sites,
    residual_check_sites_lint, std_builtin_items, std_builtin_items_count,
    std_known_codegen_errors, std_known_codegen_errors_lint, std_name_literals,
    std_name_literals_count, tactic_unchecked_arith, tcb_spec_lines, term_upward_calls,
    term_upward_calls_count, unproved_laws, unproved_laws_lint,
};
use tools::query::tests::{Diag, ItemId, Queries};
use tools::server::workers::{
    PolicyCallOutcome, PolicyCallReq, WorkerKey, WorkerKind, WorkerOs, WorkerPool, WorkerPoolErr,
};

// ---- Manifest Configuration & Lint Severity Levels --------------------------------------------------

/// Default deterministic `Steps` budget for one userland `#[lint]` or `#[metric]` worker call.
pub const DEFAULT_POLICY_STEP_BUDGET: u64 = 5_000_000u64;

/// Configured enforcement level for one lint rule in `tl.toml` `[lints]`.
pub enum LintLevel {
    /// Suppress diagnostics emitted by this lint (`allow`).
    Allow,
    /// Emit diagnostics as warnings; fails only when `--deny-warnings` is active (`warn`).
    Warn,
    /// Promote all diagnostics from this lint to hard errors (`deny`).
    Deny,
}

impl LintLevel {
    /// Canonical single-byte discriminant (`0..=2`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            LintLevel::Allow => 0u8,
            LintLevel::Warn => 1u8,
            LintLevel::Deny => 2u8,
        }
    }

    /// Canonical lowercase manifest keyword (`"allow"`, `"warn"`, `"deny"`).
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            LintLevel::Allow => "allow",
            LintLevel::Warn => "warn",
            LintLevel::Deny => "deny",
        }
    }

    /// Computes effective `DiagSeverity` after applying `self` and `--deny-warnings`, or
    /// `Option::None` when suppressed by `LintLevel::Allow`.
    pub open(pub) fn effective_severity(
        self,
        raw: DiagSeverity,
        deny_warnings: bool,
    ) -> (eff: Option<DiagSeverity>)
        ensures (self == LintLevel::Allow) ==> eff.is_none()
        ensures (self == LintLevel::Deny) ==> (eff == Option::Some(DiagSeverity::Error))
        ensures (self == LintLevel::Warn && raw == DiagSeverity::Warning && deny_warnings)
            ==> (eff == Option::Some(DiagSeverity::Error))
    {
        match self {
            LintLevel::Allow => Option::None,
            LintLevel::Deny => Option::Some(DiagSeverity::Error),
            LintLevel::Warn => match raw {
                DiagSeverity::Warning => {
                    if deny_warnings {
                        Option::Some(DiagSeverity::Error)
                    } else {
                        Option::Some(DiagSeverity::Warning)
                    }
                }
                other => Option::Some(other),
            },
        }
    }
}

impl Copy for LintLevel {
    open(pub) fn copy(&self) -> (r: LintLevel)
        ensures r == *self
    {
        match self {
            LintLevel::Allow => LintLevel::Allow,
            LintLevel::Warn => LintLevel::Warn,
            LintLevel::Deny => LintLevel::Deny,
        }
    }
}

impl Clone for LintLevel {
    open(pub) fn clone(&self) -> (c: LintLevel)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LintLevel {
    open(pub) fn eq(&self, other: &LintLevel) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([LintLevel::eq, LintLevel::tag]);
}

/// One lint registration parsed from `tl.toml` `[lints]`.
pub struct LintEntryConfig {
    /// Canonical path of the `#[lint] fn` (e.g. `"tools::policy::kernel_data_lint::kernel_data_call_tree"`).
    pub lint_path: String,
    /// Kebab-case diagnostic code controlled by this entry.
    pub code: String,
    /// Configured severity level (`allow`, `warn`, `deny`).
    pub level: LintLevel,
    /// Optional diagnostic-count ratchet ceiling from `[lints]` (`Option::None` = uncapped).
    pub max_diags: Option<u64>,
    /// True for per-item `#[lint] fn(q: &Queries, item: ItemId)` (cached per `ItemId`).
    pub per_item: bool,
    /// Deterministic `Steps` ceiling for each worker invocation.
    pub step_budget: u64,
}

impl Drop for LintEntryConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LintEntryConfig {
            lint_path,
            code,
            level: _,
            max_diags: _,
            per_item: _,
            step_budget: _,
        } = self;
        let _ = (lint_path, code);
    }
}

/// One metric + monotonic ratchet registration parsed from `tl.toml` `[ratchets]`.
pub struct MetricRatchetConfig {
    /// Canonical path of the `#[metric] fn(q: &Queries) -> u64`.
    pub metric_path: String,
    /// Manifest `[ratchets]` budget entry (`name = max_allowed`, zero hardcoded caps).
    pub ratchet: RatchetSpec,
    /// Deterministic `Steps` ceiling for this metric invocation.
    pub step_budget: u64,
}

impl Drop for MetricRatchetConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MetricRatchetConfig { metric_path, ratchet, step_budget: _ } = self;
        let _ = (metric_path, ratchet);
    }
}

/// Complete manifest-driven configuration executed by `tools/lint/runner.tl`.
pub struct LintRunConfig {
    /// Policy crate names registered in `tl.toml` `[lints] crates = [..]`.
    pub lint_crates: Vec<String>,
    /// Configured `#[lint]` entries (levels + optional diagnostic-count ceilings).
    pub lints: Vec<LintEntryConfig>,
    /// Configured `#[metric]` entries paired with `[ratchets]` caps.
    pub ratchets: Vec<MetricRatchetConfig>,
    /// CLI `--deny-warnings` flag (fails the run if any warning is emitted).
    pub deny_warnings: bool,
    /// Emit machine-readable JSON (`--json`) instead of rustc-layout text.
    pub json_output: bool,
    /// Default deterministic `Steps` budget when an entry omits an explicit budget.
    pub default_step_budget: u64,
}

impl Drop for LintRunConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LintRunConfig {
            lint_crates,
            lints,
            ratchets,
            deny_warnings: _,
            json_output: _,
            default_step_budget: _,
        } = self;
        let _ = (lint_crates, lints, ratchets);
    }
}

// ---- Per-Item Cache Key, Outcome Rows, Reports & Errors ---------------------------------------------

/// Stable memoization key for a per-item `#[lint] fn(q: &Queries, item: ItemId)` invocation.
///
/// Anchored to path-stable `ItemId` and `crate_source_hash` so unchanged items skip re-linting.
pub struct LintItemCacheKey {
    /// Stable `ItemId`.
    pub item_id: ItemId,
    /// Canonical path digest of the item.
    pub item_path_digest: Digest,
    /// Crate source digest.
    pub crate_source_hash: Digest,
    /// Canonical lint path string.
    pub lint_path: String,
}

impl Drop for LintItemCacheKey {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LintItemCacheKey {
            item_id: _,
            item_path_digest: _,
            crate_source_hash: _,
            lint_path,
        } = self;
        let _ = lint_path;
    }
}

/// Execution summary for one registered `#[lint]` rule.
pub struct LintOutcomeRow {
    /// Canonical lint path executed.
    pub lint_path: String,
    /// Configured lint level.
    pub level: LintLevel,
    /// Number of raw diagnostics returned by the lint.
    pub raw_diag_count: u64,
    /// Number of error-severity diagnostics after applying `level` and `--deny-warnings`.
    pub effective_errors: u64,
    /// Number of warning-severity diagnostics after applying `level` and `--deny-warnings`.
    pub effective_warnings: u64,
    /// Optional ratchet verdict when `[lints]` capped diagnostic count (`max_diags`).
    pub cap_verdict: Option<RatchetVerdict>,
    /// Actionable ratchet-lowering hint when `cap_verdict == Some(RatchetVerdict::Tighten { .. })`.
    pub tighten_hint: Option<String>,
    /// Deterministic `Steps` spent executing this lint.
    pub steps_spent: u64,
}

impl Drop for LintOutcomeRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LintOutcomeRow {
            lint_path,
            level: _,
            raw_diag_count: _,
            effective_errors: _,
            effective_warnings: _,
            cap_verdict: _,
            tighten_hint,
            steps_spent: _,
        } = self;
        let _ = (lint_path, tighten_hint);
    }
}

/// Execution summary for one manifest `[ratchets]` `#[metric]` check.
pub struct RatchetOutcomeRow {
    /// Canonical `[ratchets]` metric key in `tl.toml`.
    pub name: String,
    /// Measured `u64` value returned by the `#[metric] fn`.
    pub measured: u64,
    /// Monotonic ceiling loaded from `tl.toml` `[ratchets]`.
    pub cap: u64,
    /// Monotonic comparison outcome (`Ok`, `Tighten { saved }`, or `Exceeded { over_by }`).
    pub verdict: RatchetVerdict,
    /// Actionable ratchet-lowering hint populated whenever `measured < cap` (`Tighten`).
    pub tighten_hint: Option<String>,
    /// Deterministic `Steps` spent computing this metric.
    pub steps_spent: u64,
}

impl Drop for RatchetOutcomeRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RatchetOutcomeRow {
            name,
            measured: _,
            cap: _,
            verdict: _,
            tighten_hint,
            steps_spent: _,
        } = self;
        let _ = (name, tighten_hint);
    }
}

/// Complete result of running the lint & ratchet harness over a crate or workspace.
pub struct LintRunReport {
    /// Per-lint execution rows in deterministic manifest order.
    pub lint_rows: Vec<LintOutcomeRow>,
    /// Per-metric ratchet evaluation rows in deterministic manifest order.
    pub ratchet_rows: Vec<RatchetOutcomeRow>,
    /// All surviving effective diagnostics across all executed lints.
    pub diagnostics: Vec<Diag>,
    /// Total effective error count.
    pub error_count: usize,
    /// Total effective warning count.
    pub warning_count: usize,
    /// Count of ratchets (metric or lint diagnostic caps) with `RatchetVerdict::Exceeded`.
    pub ratchet_exceeded_count: usize,
    /// Count of ratchets with `RatchetVerdict::Tighten` (measured strictly below cap).
    pub ratchet_tighten_count: usize,
    /// Whether `--deny-warnings` was enabled for this run.
    pub deny_warnings: bool,
    /// Final pass/fail verdict (`lint_run_passes(...)`).
    pub passed: bool,
}

impl Drop for LintRunReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LintRunReport {
            lint_rows,
            ratchet_rows,
            diagnostics,
            error_count: _,
            warning_count: _,
            ratchet_exceeded_count: _,
            ratchet_tighten_count: _,
            deny_warnings: _,
            passed: _,
        } = self;
        let _ = (lint_rows, ratchet_rows, diagnostics);
    }
}

/// Errors returned by the lint & ratchet runner harness.
pub enum LintRunnerErr {
    /// `tl.toml` `[lints]` / `[ratchets]` section failed parsing or validation.
    ManifestParseError(String),
    /// Sandboxed `WorkerPool` failed to spawn or execute a policy worker.
    WorkerFailed(WorkerPoolErr),
    /// Policy worker returned a wall-clock timeout or deterministic crash.
    PolicyCallFailed {
        /// Canonical path of the failing lint or metric.
        policy_path: String,
        /// Failure diagnostic message.
        message: String,
        /// False when killed by the wall-clock watchdog (`"timeout (not cached)"`).
        deterministic: bool,
    },
    /// Manifest referenced a `#[metric]` or `#[lint]` path not registered in the active worker.
    UnknownPolicyFn(String),
    /// Filesystem I/O failure reading `tl.toml`.
    Os(OsError),
}

impl Drop for LintRunnerErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            LintRunnerErr::ManifestParseError(s) | LintRunnerErr::UnknownPolicyFn(s) => {
                let _ = s;
            }
            LintRunnerErr::PolicyCallFailed { policy_path, message, deterministic: _ } => {
                let _ = (policy_path, message);
            }
            LintRunnerErr::WorkerFailed(_) | LintRunnerErr::Os(_) => {}
        }
    }
}

// ---- Pure Gate-Pass & Ratchet-Lowering Hint Logic ---------------------------------------------------

/// Normative pass/fail predicate for a lint & ratchet run:
/// - fails if any error occurred (`error_count > 0`);
/// - fails if any monotonic ratchet exceeded its `tl.toml` cap (`ratchet_exceeded > 0`);
/// - fails if `--deny-warnings` is active and any warning was emitted (`deny_warnings && warning_count > 0`);
/// - `RatchetVerdict::Tighten` (`actual < cap`) ALWAYS passes and emits a lowering hint.
pub open(pub) fn lint_run_passes(
    error_count: usize,
    warning_count: usize,
    ratchet_exceeded: usize,
    deny_warnings: bool,
) -> (ok: bool)
    ensures (error_count > 0usize) ==> !ok
    ensures (ratchet_exceeded > 0usize) ==> !ok
    ensures (deny_warnings && warning_count > 0usize) ==> !ok
    ensures ok <==> (error_count == 0usize
        && ratchet_exceeded == 0usize
        && (!deny_warnings || warning_count == 0usize))
{
    error_count == 0usize
        && ratchet_exceeded == 0usize
        && (!deny_warnings || warning_count == 0usize)
}

/// Evaluates one measured `[ratchets]` metric against `spec` and produces a `RatchetOutcomeRow`,
/// ALWAYS attaching an actionable ratchet-lowering hint when `measured < spec.max_allowed`.
pub fn build_ratchet_outcome(
    spec: &RatchetSpec,
    measured: u64,
    steps_spent: u64,
) -> (row: RatchetOutcomeRow) with Alloc
    ensures row.measured == measured && row.cap == spec.max_allowed
    ensures row.verdict == evaluate_ratchet(spec, measured)
    ensures (measured < spec.max_allowed) ==> (row.verdict.passed() && row.tighten_hint.is_some())
    ensures (measured >= spec.max_allowed) ==> row.tighten_hint.is_none()
{
    let verdict = evaluate_ratchet(spec, measured);
    let tighten_hint = match verdict {
        RatchetVerdict::Tighten { saved: _ } => {
            let mut msg = String::from_str("ratchet `");
            msg.push_str(spec.name.as_str());
            msg.push_str("` improved strictly below cap; tighten `[ratchets]` in `tl.toml`");
            Option::Some(msg)
        }
        RatchetVerdict::Ok | RatchetVerdict::Exceeded { .. } => Option::None,
    };
    RatchetOutcomeRow {
        name: spec.name.clone(),
        measured,
        cap: spec.max_allowed,
        verdict,
        tighten_hint,
        steps_spent,
    }
}

/// Ghost predicate: every `RatchetOutcomeRow` in `rows` with `measured < cap` carries a
/// `Tighten` verdict and a non-`None` ratchet-lowering hint.
pub open(pub) ghost fn ratchet_rows_have_tighten_hints_spec(rows: Seq<RatchetOutcomeRow>) -> Prop {
    forall i: Nat {
        (i < rows.len() && rows.index_at(i).measured < rows.index_at(i).cap)
            ==> (rows.index_at(i).verdict.passed() && rows.index_at(i).tighten_hint.is_some())
    }
}

// ---- Manifest Parsing, Sandboxed Worker Execution & Static Policy Dispatch --------------------------

// ---- Private TOML Parsing, Policy Dispatch & Report Helpers -----------------------------------------

/// Strips a trailing `#` TOML comment outside double-quoted strings and trims ASCII whitespace.
fn strip_toml_comment(line: &str) -> (clean: &str) from line {
    let bs = line.as_bytes();
    let mut in_quotes = false;
    let mut escaped = false;
    let mut end = bs.len();
    for i in 0usize..bs.len() {
        let b = bs[i];
        if in_quotes {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_quotes = false;
            }
        } else if b == b'"' {
            in_quotes = true;
        } else if b == b'#' {
            end = i;
            break;
        }
    }
    if line.is_char_boundary(end) {
        line.sub_slice(0usize, end).trim_ascii()
    } else {
        line.trim_ascii()
    }
}

/// Parses an unsigned decimal integer (allowing `_` separators) into `Option<u64>`.
fn parse_toml_u64(raw: &str) -> Option<u64> {
    let s = raw.trim_ascii();
    if s.is_empty() {
        return Option::None;
    }
    let bs = s.as_bytes();
    let mut acc: u64 = 0u64;
    let mut saw_digit = false;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == b'_' {
            continue;
        }
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        saw_digit = true;
        let Option::Some(m) = acc.checked_mul(10u64) else {
            return Option::None;
        };
        let Option::Some(sum) = m.checked_add((b - b'0') as u64) else {
            return Option::None;
        };
        acc = sum;
    }
    if saw_digit {
        Option::Some(acc)
    } else {
        Option::None
    }
}

/// Unquotes a TOML double-quoted string literal `"..."`.
fn parse_toml_string(raw: &str) -> Option<String> with Alloc {
    let s = raw.trim_ascii();
    if s.len() < 2usize || !s.starts_with("\"") || !s.ends_with("\"") {
        return Option::None;
    }
    let inner = s.sub_slice(1usize, s.len() - 1usize);
    Option::Some(String::from_str(inner))
}

/// Parses a `LintLevel` keyword (`"allow"`, `"warn"`, `"deny"`).
fn parse_lint_level_str(s: &str) -> Option<LintLevel> {
    if s == "allow" {
        Option::Some(LintLevel::Allow)
    } else if s == "warn" {
        Option::Some(LintLevel::Warn)
    } else if s == "deny" {
        Option::Some(LintLevel::Deny)
    } else {
        Option::None
    }
}

/// Splits a comma-separated TOML array or inline-table body while respecting quoted strings.
fn split_toml_top_level_commas(body: &str) -> Vec<String> with Alloc {
    let mut parts: Vec<String> = Vec::new();
    let bs = body.as_bytes();
    let mut in_quotes = false;
    let mut escaped = false;
    let mut start: usize = 0usize;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if in_quotes {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_quotes = false;
            }
        } else if b == b'"' {
            in_quotes = true;
        } else if b == b',' {
            if body.is_char_boundary(start) && body.is_char_boundary(i) {
                let seg = body.sub_slice(start, i).trim_ascii();
                if !seg.is_empty() {
                    parts.push(String::from_str(seg));
                }
            }
            start = i + 1usize;
        }
    }
    if start < bs.len() && body.is_char_boundary(start) {
        let seg = body.sub_slice(start, bs.len()).trim_ascii();
        if !seg.is_empty() {
            parts.push(String::from_str(seg));
        }
    }
    parts
}

/// Splits a `key = value` TOML assignment on the first `=` outside quotes.
fn split_toml_kv(line: &str) -> (r: Option<(&str, &str)>) from line {
    let bs = line.as_bytes();
    let mut in_quotes = false;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == b'"' {
            in_quotes = !in_quotes;
        } else if !in_quotes && b == b'=' {
            if line.is_char_boundary(i) && line.is_char_boundary(i + 1usize) {
                let k = line.sub_slice(0usize, i).trim_ascii();
                let v = line.sub_slice(i + 1usize, bs.len()).trim_ascii();
                return Option::Some((k, v));
            }
        }
    }
    Option::None
}

/// Safely constructs a `RatchetOutcomeRow`, respecting `build_ratchet_outcome`'s length bound
/// while preserving its full postcondition contract.
fn build_ratchet_outcome_checked(
    spec: &RatchetSpec,
    measured: u64,
    steps_spent: u64,
) -> (row: RatchetOutcomeRow) with Alloc
    ensures row.measured == measured && row.cap == spec.max_allowed
    ensures row.verdict == evaluate_ratchet(spec, measured)
    ensures (measured < spec.max_allowed) ==> (row.verdict.passed() && row.tighten_hint.is_some())
    ensures (measured >= spec.max_allowed) ==> row.tighten_hint.is_none()
{
    let max_len: usize = isize::MAX.cast_unsigned();
    if spec.name.len() <= max_len - 73usize {
        build_ratchet_outcome(spec, measured, steps_spent)
    } else {
        let verdict = evaluate_ratchet(spec, measured);
        let tighten_hint = match verdict {
            RatchetVerdict::Tighten { saved: _ } => Option::Some(String::from_str(
                "ratchet improved strictly below cap; tighten `[ratchets]` in `tl.toml`",
            )),
            RatchetVerdict::Ok | RatchetVerdict::Exceeded { .. } => Option::None,
        };
        RatchetOutcomeRow {
            name: spec.name.clone(),
            measured,
            cap: spec.max_allowed,
            verdict,
            tighten_hint,
            steps_spent,
        }
    }
}

/// Applies `level` and `deny_warnings` to raw `diags`, appending surviving effective diagnostics
/// to `all_diags` and returning `(effective_errors, effective_warnings)`.
fn apply_lint_level_to_diags(
    raw_diags: &[Diag],
    level: LintLevel,
    deny_warnings: bool,
    all_diags: &mut Vec<Diag>,
) -> (counts: (u64, u64)) with Alloc {
    let mut errs: u64 = 0u64;
    let mut warns: u64 = 0u64;
    for i in 0usize..raw_diags.len() {
        let raw = &raw_diags[i];
        if let Option::Some(eff_sev) = level.effective_severity(raw.severity, deny_warnings) {
            let mut d = raw.clone();
            d.severity = eff_sev;
            match eff_sev {
                DiagSeverity::Error => {
                    errs = errs.saturating_add(1u64);
                }
                DiagSeverity::Warning => {
                    warns = warns.saturating_add(1u64);
                }
                DiagSeverity::Note | DiagSeverity::Help => {}
            }
            all_diags.push(d);
        }
    }
    (errs, warns)
}

/// Extracts the trailing identifier segment of a canonical policy function path (`a::b::name` -> `name`).
fn policy_leaf_name(path: &str) -> (leaf: &str) from path {
    let bs = path.as_bytes();
    let mut start: usize = 0usize;
    if bs.len() >= 2usize {
        for i in 0usize..(bs.len() - 1usize) {
            if bs[i] == b':' && bs[i + 1usize] == b':' {
                start = i + 2usize;
            }
        }
    }
    if path.is_char_boundary(start) {
        path.sub_slice(start, bs.len())
    } else {
        path
    }
}

/// Dispatches a built-in unit-wide `#[lint]` function by canonical path or short name.
fn invoke_builtin_unit_lint(q: &Queries, path: &str) -> Option<Vec<Diag>>
    with Steps + Alloc + div + trap
{
    let name = policy_leaf_name(path);
    if name == "crate_upward_edges" || name == "crate-upward-edge" {
        Option::Some(crate_upward_edges(q))
    } else if name == "term_upward_calls" || name == "term-upward-call" {
        Option::Some(term_upward_calls(q))
    } else if name == "pure_prover_source_leaks" || name == "pure-prover-source-leak" {
        Option::Some(pure_prover_source_leaks(q))
    } else if name == "pure_prover_lowering_calls" || name == "pure-prover-lowering-call" {
        Option::Some(pure_prover_lowering_calls(q))
    } else if name == "misfiled_prover_fns" || name == "misfiled-prover-fn" {
        Option::Some(misfiled_prover_fns(q))
    } else if name == "misfiled_term_fns" || name == "misfiled-term-fn" {
        Option::Some(misfiled_term_fns(q))
    } else if name == "pcb_exec_or_compiler_leaks" || name == "pcb-layer-leak" {
        Option::Some(pcb_exec_or_compiler_leaks(q))
    } else if name == "lang_std_or_alloc_leaks" || name == "lang-layer-leak" {
        Option::Some(lang_std_or_alloc_leaks(q))
    } else if name == "lang_key_crate_restriction" || name == "lang-key-disallowed-crate" {
        Option::Some(lang_key_crate_restriction(q))
    } else if name == "std_builtin_items" || name == "std-builtin-item" {
        Option::Some(std_builtin_items(q))
    } else if name == "std_name_literals" || name == "std-name-literal" {
        Option::Some(std_name_literals(q))
    } else if name == "byte_compare_predicates" || name == "byte-compare-predicate" {
        Option::Some(byte_compare_predicates(q))
    } else if name == "linear_sig_scans" || name == "linear-sig-scan" {
        Option::Some(linear_sig_scans(q))
    } else if name == "unproved_laws_lint" || name == "unproved-law" {
        Option::Some(unproved_laws_lint(q))
    } else if name == "main_law_waivers_lint" || name == "main-law-waiver" {
        Option::Some(main_law_waivers_lint(q))
    } else if name == "std_known_codegen_errors_lint" || name == "std-codegen-error" {
        Option::Some(std_known_codegen_errors_lint(q))
    } else if name == "dropped_passes_lint" || name == "pass-dropped" {
        Option::Some(dropped_passes_lint(q))
    } else if name == "residual_check_sites_lint" || name == "residual-check-site" {
        Option::Some(residual_check_sites_lint(q))
    } else if name == "kernel_data_call_tree" {
        Option::Some(kernel_data_call_tree(q))
    } else if name == "sim_witness_rule_citations" || name == "unmarked-rule-citation" {
        Option::Some(sim_witness_rule_citations(q))
    } else if name == "cost_line_backing" || name == "cost-line" {
        Option::Some(cost_line_backing(q))
    } else if name == "bringup_subset_crate" {
        Option::Some(bringup_subset_crate(q))
    } else {
        Option::None
    }
}

/// Dispatches a built-in per-item `#[lint]` function by canonical path or short name.
fn invoke_builtin_item_lint(q: &Queries, path: &str, item: ItemId) -> Option<Vec<Diag>>
    with Steps + Alloc + div + trap
{
    let name = policy_leaf_name(path);
    if name == "open_body" || name == "open-exec-fn" {
        Option::Some(open_body(q, item))
    } else if name == "prelude_shadowing" || name == "prelude-shadowing" {
        Option::Some(prelude_shadowing(q, item))
    } else if name == "tactic_unchecked_arith" || name == "tactic-unchecked-arith" {
        Option::Some(tactic_unchecked_arith(q, item))
    } else if name == "kernel_data_item_check" {
        Option::Some(kernel_data_item_check(q, item))
    } else if name == "sim_witness_rule_citations_item" {
        Option::Some(sim_witness_rule_citations_item(q, item))
    } else if name == "cost_line_backing_item" {
        Option::Some(cost_line_backing_item(q, item))
    } else if name == "bringup_subset_item" {
        Option::Some(bringup_subset_item(q, item))
    } else {
        Option::None
    }
}

/// Dispatches a built-in `#[metric]` function by canonical path or manifest `[ratchets]` key.
fn invoke_builtin_metric(q: &Queries, path: &str) -> Option<u64> with Steps + Alloc + div + trap {
    let name = policy_leaf_name(path);
    if name == "crate_upward_edges_count" || name == "crate_upward_edges" {
        Option::Some(crate_upward_edges_count(q))
    } else if name == "term_upward_calls_count" || name == "term_upward_calls" {
        Option::Some(term_upward_calls_count(q))
    } else if name == "pure_prover_source_leaks_count" || name == "pure_prover_source_leaks" {
        Option::Some(pure_prover_source_leaks_count(q))
    } else if name == "pure_prover_lowering_calls_count" || name == "pure_prover_lowering_calls" {
        Option::Some(pure_prover_lowering_calls_count(q))
    } else if name == "misfiled_prover_fns_count" || name == "misfiled_prover_fns" {
        Option::Some(misfiled_prover_fns_count(q))
    } else if name == "misfiled_term_fns_count" || name == "misfiled_term_fns" {
        Option::Some(misfiled_term_fns_count(q))
    } else if name == "pcb_exec_or_compiler_leaks_count" || name == "pcb_exec_or_compiler_leaks" {
        Option::Some(pcb_exec_or_compiler_leaks_count(q))
    } else if name == "lang_std_or_alloc_leaks_count" || name == "lang_std_or_alloc_leaks" {
        Option::Some(lang_std_or_alloc_leaks_count(q))
    } else if name == "lang_key_count" {
        Option::Some(lang_key_count(q))
    } else if name == "std_builtin_items_count" || name == "std_builtin_items" {
        Option::Some(std_builtin_items_count(q))
    } else if name == "std_name_literals_count" || name == "std_name_literals" {
        Option::Some(std_name_literals_count(q))
    } else if name == "byte_compare_predicates_count" || name == "byte_compare_predicates" {
        Option::Some(byte_compare_predicates_count(q))
    } else if name == "linear_sig_scans_count" || name == "linear_sig_scans" {
        Option::Some(linear_sig_scans_count(q))
    } else if name == "open_fns" {
        Option::Some(open_fns(q))
    } else if name == "unproved_laws" {
        Option::Some(unproved_laws(q))
    } else if name == "known_unsound_cases" {
        Option::Some(known_unsound_cases(q))
    } else if name == "main_law_waivers" {
        Option::Some(main_law_waivers(q))
    } else if name == "std_known_codegen_errors" {
        Option::Some(std_known_codegen_errors(q))
    } else if name == "dropped_passes" {
        Option::Some(dropped_passes(q))
    } else if name == "binary_size_bytes" {
        Option::Some(binary_size_bytes(q))
    } else if name == "residual_check_sites" {
        Option::Some(residual_check_sites(q))
    } else if name == "tcb_spec_lines" {
        Option::Some(tcb_spec_lines(q))
    } else if name == "lang_crate_lines" {
        Option::Some(lang_crate_lines(q))
    } else if name == "kernel_data_violations" {
        Option::Some(kernel_data_violations(q))
    } else if name == "unmarked_rule_citations" {
        Option::Some(unmarked_rule_citations(q))
    } else if name == "invalid_cost_lines" {
        Option::Some(invalid_cost_lines(q))
    } else if name == "bringup_subset_violations" {
        Option::Some(bringup_subset_violations(q))
    } else {
        Option::None
    }
}

/// Parses `[lints]` and `[ratchets]` tables from `tl.toml` text into `LintRunConfig`.
pub fn parse_lint_manifest(
    toml_text: &str,
    deny_warnings: bool,
    json_output: bool,
) -> (res: Result<LintRunConfig, LintRunnerErr>) with Alloc + div
    ensures match &res {
        Result::Ok(cfg) => cfg.deny_warnings == deny_warnings && cfg.json_output == json_output,
        Result::Err(_) => true,
    }
{
    let mut lint_crates: Vec<String> = Vec::new();
    let mut lints: Vec<LintEntryConfig> = Vec::new();
    let mut ratchets: Vec<MetricRatchetConfig> = Vec::new();
    let mut default_step_budget: u64 = DEFAULT_POLICY_STEP_BUDGET;

    // 0 = none/other, 1 = [lints], 2 = [ratchets]
    let mut section: u8 = 0u8;
    let bs = toml_text.as_bytes();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i <= bs.len()
        invariant start <= i && i <= bs.len()
        decreases bs.len() + 1usize - i
    {
        if i == bs.len() || bs[i] == b'\n' {
            if toml_text.is_char_boundary(start) && toml_text.is_char_boundary(i) {
                let line = strip_toml_comment(toml_text.sub_slice(start, i));
                if !line.is_empty() {
                    if line.starts_with("[") && line.ends_with("]") {
                        let hdr = line.sub_slice(1usize, line.len() - 1usize).trim_ascii();
                        if hdr == "lints" {
                            section = 1u8;
                        } else if hdr == "ratchets" {
                            section = 2u8;
                        } else {
                            section = 0u8;
                        }
                    } else if section == 1u8 || section == 2u8 {
                        let Option::Some((raw_key, val)) = split_toml_kv(line) else {
                            return Result::Err(LintRunnerErr::ManifestParseError(
                                String::from_str("expected `key = value` in `[lints]` / `[ratchets]`"),
                            ));
                        };
                        let key = match parse_toml_string(raw_key) {
                            Option::Some(unq) => unq,
                            Option::None => String::from_str(raw_key),
                        };
                        if section == 1u8 {
                            if key.as_str() == "crates" {
                                if !val.starts_with("[") || !val.ends_with("]") {
                                    return Result::Err(LintRunnerErr::ManifestParseError(
                                        String::from_str("`[lints] crates` must be a string array `[..]`"),
                                    ));
                                }
                                let inner = val.sub_slice(1usize, val.len() - 1usize);
                                let elems = split_toml_top_level_commas(inner);
                                for ei in 0usize..elems.len() {
                                    let Option::Some(c_name) = parse_toml_string(elems[ei].as_str()) else {
                                        return Result::Err(LintRunnerErr::ManifestParseError(
                                            String::from_str("invalid crate string in `[lints] crates`"),
                                        ));
                                    };
                                    lint_crates.push(c_name);
                                }
                            } else if key.as_str() == "step_budget" {
                                let Option::Some(sb) = parse_toml_u64(val) else {
                                    return Result::Err(LintRunnerErr::ManifestParseError(
                                        String::from_str("invalid integer for `[lints] step_budget`"),
                                    ));
                                };
                                default_step_budget = sb;
                            } else if val.starts_with("\"") {
                                let Option::Some(lvl_str) = parse_toml_string(val) else {
                                    return Result::Err(LintRunnerErr::ManifestParseError(
                                        String::from_str("invalid quoted string in `[lints]`"),
                                    ));
                                };
                                let Option::Some(level) = parse_lint_level_str(lvl_str.as_str()) else {
                                    return Result::Err(LintRunnerErr::ManifestParseError(
                                        String::from_str("unknown lint level; expected `allow`, `warn`, or `deny`"),
                                    ));
                                };
                                lints.push(LintEntryConfig {
                                    lint_path: key.clone(),
                                    code: key,
                                    level,
                                    max_diags: Option::None,
                                    per_item: false,
                                    step_budget: default_step_budget,
                                });
                            } else if val.starts_with("{") && val.ends_with("}") {
                                let inner = val.sub_slice(1usize, val.len() - 1usize);
                                let pairs = split_toml_top_level_commas(inner);
                                let mut lint_path = key.clone();
                                let mut level = LintLevel::Warn;
                                let mut max_diags: Option<u64> = Option::None;
                                let mut per_item = false;
                                let mut step_budget = default_step_budget;
                                for pi in 0usize..pairs.len() {
                                    let Option::Some((fk, fv)) = split_toml_kv(pairs[pi].as_str()) else {
                                        return Result::Err(LintRunnerErr::ManifestParseError(
                                            String::from_str("malformed field in `[lints]` inline table"),
                                        ));
                                    };
                                    if fk == "level" {
                                        let Option::Some(ls) = parse_toml_string(fv) else {
                                            return Result::Err(LintRunnerErr::ManifestParseError(
                                                String::from_str("`level` must be a quoted string"),
                                            ));
                                        };
                                        let Option::Some(lv) = parse_lint_level_str(ls.as_str()) else {
                                            return Result::Err(LintRunnerErr::ManifestParseError(
                                                String::from_str("unknown lint `level`"),
                                            ));
                                        };
                                        level = lv;
                                    } else if fk == "path" {
                                        let Option::Some(ps) = parse_toml_string(fv) else {
                                            return Result::Err(LintRunnerErr::ManifestParseError(
                                                String::from_str("`path` must be a quoted string"),
                                            ));
                                        };
                                        lint_path = ps;
                                    } else if fk == "max_diags" || fk == "max" {
                                        let Option::Some(cap) = parse_toml_u64(fv) else {
                                            return Result::Err(LintRunnerErr::ManifestParseError(
                                                String::from_str("`max_diags` must be a non-negative integer"),
                                            ));
                                        };
                                        max_diags = Option::Some(cap);
                                    } else if fk == "per_item" {
                                        if fv == "true" {
                                            per_item = true;
                                        } else if fv == "false" {
                                            per_item = false;
                                        } else {
                                            return Result::Err(LintRunnerErr::ManifestParseError(
                                                String::from_str("`per_item` must be `true` or `false`"),
                                            ));
                                        }
                                    } else if fk == "step_budget" {
                                        let Option::Some(sb) = parse_toml_u64(fv) else {
                                            return Result::Err(LintRunnerErr::ManifestParseError(
                                                String::from_str("`step_budget` must be an integer"),
                                            ));
                                        };
                                        step_budget = sb;
                                    }
                                }
                                lints.push(LintEntryConfig {
                                    lint_path,
                                    code: key,
                                    level,
                                    max_diags,
                                    per_item,
                                    step_budget,
                                });
                            } else if let Option::Some(cap) = parse_toml_u64(val) {
                                lints.push(LintEntryConfig {
                                    lint_path: key.clone(),
                                    code: key,
                                    level: LintLevel::Warn,
                                    max_diags: Option::Some(cap),
                                    per_item: false,
                                    step_budget: default_step_budget,
                                });
                            } else {
                                return Result::Err(LintRunnerErr::ManifestParseError(
                                    String::from_str("unrecognized value in `[lints]`"),
                                ));
                            }
                        } else {
                            // section == 2: [ratchets]
                            if val.starts_with("{") && val.ends_with("}") {
                                let inner = val.sub_slice(1usize, val.len() - 1usize);
                                let pairs = split_toml_top_level_commas(inner);
                                let mut metric_path = key.clone();
                                let mut cap_opt: Option<u64> = Option::None;
                                let mut step_budget = default_step_budget;
                                for pi in 0usize..pairs.len() {
                                    let Option::Some((fk, fv)) = split_toml_kv(pairs[pi].as_str()) else {
                                        return Result::Err(LintRunnerErr::ManifestParseError(
                                            String::from_str("malformed field in `[ratchets]` inline table"),
                                        ));
                                    };
                                    if fk == "max" || fk == "max_allowed" {
                                        cap_opt = parse_toml_u64(fv);
                                    } else if fk == "path" {
                                        if let Option::Some(ps) = parse_toml_string(fv) {
                                            metric_path = ps;
                                        }
                                    } else if fk == "step_budget" {
                                        if let Option::Some(sb) = parse_toml_u64(fv) {
                                            step_budget = sb;
                                        }
                                    }
                                }
                                let Option::Some(max_allowed) = cap_opt else {
                                    return Result::Err(LintRunnerErr::ManifestParseError(
                                        String::from_str("missing integer `max` in `[ratchets]` entry"),
                                    ));
                                };
                                ratchets.push(MetricRatchetConfig {
                                    metric_path,
                                    ratchet: RatchetSpec { name: key, max_allowed },
                                    step_budget,
                                });
                            } else {
                                let Option::Some(max_allowed) = parse_toml_u64(val) else {
                                    return Result::Err(LintRunnerErr::ManifestParseError(
                                        String::from_str("expected non-negative integer in `[ratchets]`"),
                                    ));
                                };
                                ratchets.push(MetricRatchetConfig {
                                    metric_path: key.clone(),
                                    ratchet: RatchetSpec { name: key, max_allowed },
                                    step_budget: default_step_budget,
                                });
                            }
                        }
                    }
                }
            }
            start = i + 1usize;
        }
        i += 1usize;
    }

    Result::Ok(LintRunConfig {
        lint_crates,
        lints,
        ratchets,
        deny_warnings,
        json_output,
        default_step_budget,
    })
}

/// Executes all manifest-registered `[lints]` and `[ratchets]` inside a sandboxed
/// `WorkerKind::LintMetric` process managed by `pool`.
pub fn run_lint_suite_sandboxed(
    pool: &mut WorkerPool,
    worker_key: WorkerKey,
    q: &Queries,
    cfg: &LintRunConfig,
    queries_snapshot_bytes: &[u8],
) -> (res: Result<LintRunReport, LintRunnerErr>) with WorkerOs + Trace + Steps + Alloc + div
    requires worker_key.kind == WorkerKind::LintMetric
    ensures match &res {
        Result::Ok(rep) => rep.deny_warnings == cfg.deny_warnings
            && rep.passed
                == lint_run_passes(
                    rep.error_count,
                    rep.warning_count,
                    rep.ratchet_exceeded_count,
                    rep.deny_warnings,
                )
            && ratchet_rows_have_tighten_hints_spec(rep.ratchet_rows.view()),
        Result::Err(_) => true,
    }
{
    let mut lint_rows: Vec<LintOutcomeRow> = Vec::with_capacity(cfg.lints.len());
    let mut ratchet_rows: Vec<RatchetOutcomeRow> = Vec::with_capacity(cfg.ratchets.len());
    let mut diagnostics: Vec<Diag> = Vec::new();
    let mut error_count: usize = 0usize;
    let mut warning_count: usize = 0usize;
    let mut ratchet_exceeded_count: usize = 0usize;
    let mut ratchet_tighten_count: usize = 0usize;

    let all_items = q.all_items();
    for li in 0usize..cfg.lints.len() {
        Steps::tick(1u64);
        let entry = &cfg.lints[li];
        let budget = if entry.step_budget > 0u64 {
            entry.step_budget
        } else {
            cfg.default_step_budget
        };

        if entry.level == LintLevel::Allow && entry.max_diags.is_none() {
            lint_rows.push(LintOutcomeRow {
                lint_path: entry.lint_path.clone(),
                level: entry.level,
                raw_diag_count: 0u64,
                effective_errors: 0u64,
                effective_warnings: 0u64,
                cap_verdict: Option::None,
                tighten_hint: Option::None,
                steps_spent: 0u64,
            });
            continue;
        }

        let mut raw_diag_count: u64 = 0u64;
        let mut eff_errs: u64 = 0u64;
        let mut eff_warns: u64 = 0u64;
        let mut total_steps: u64 = 0u64;

        let call_count = if entry.per_item { all_items.len() } else { 1usize };
        for ci in 0usize..call_count {
            Steps::tick(1u64);
            let mut snap_copy: Vec<u8> = Vec::with_capacity(queries_snapshot_bytes.len());
            snap_copy.extend_from_slice(queries_snapshot_bytes);
            let req = PolicyCallReq {
                policy_fn_path: entry.lint_path.clone(),
                queries_snapshot_bytes: snap_copy,
                item_id: if entry.per_item {
                    Option::Some(all_items[ci].id.index())
                } else {
                    Option::None
                },
                step_budget: budget,
            };
            let outcome = match pool.run_policy_call(worker_key, &req) {
                Result::Ok(o) => o,
                Result::Err(werr) => return Result::Err(LintRunnerErr::WorkerFailed(werr)),
            };
            match outcome {
                PolicyCallOutcome::LintDiags { diags, steps_spent } => {
                    total_steps = total_steps.saturating_add(steps_spent);
                    raw_diag_count = raw_diag_count.saturating_add(diags.len() as u64);
                    let (de, dw) = apply_lint_level_to_diags(
                        diags.as_slice(),
                        entry.level,
                        cfg.deny_warnings,
                        &mut diagnostics,
                    );
                    eff_errs = eff_errs.saturating_add(de);
                    eff_warns = eff_warns.saturating_add(dw);
                }
                PolicyCallOutcome::MetricValue { .. } => {
                    return Result::Err(LintRunnerErr::UnknownPolicyFn(entry.lint_path.clone()));
                }
                PolicyCallOutcome::Failed { message, deterministic } => {
                    return Result::Err(LintRunnerErr::PolicyCallFailed {
                        policy_path: entry.lint_path.clone(),
                        message,
                        deterministic,
                    });
                }
            }
        }

        error_count = error_count.saturating_add(if eff_errs <= (usize::MAX as u64) {
            usize::narrow(eff_errs)
        } else {
            usize::MAX
        });
        warning_count = warning_count.saturating_add(if eff_warns <= (usize::MAX as u64) {
            usize::narrow(eff_warns)
        } else {
            usize::MAX
        });

        let (cap_verdict, tighten_hint) = match entry.max_diags {
            Option::Some(cap) => {
                let spec = RatchetSpec {
                    name: entry.code.clone(),
                    max_allowed: cap,
                };
                let v = evaluate_ratchet(&spec, raw_diag_count);
                match v {
                    RatchetVerdict::Exceeded { .. } => {
                        ratchet_exceeded_count = ratchet_exceeded_count.saturating_add(1usize);
                        (Option::Some(v), Option::None)
                    }
                    RatchetVerdict::Tighten { .. } => {
                        ratchet_tighten_count = ratchet_tighten_count.saturating_add(1usize);
                        let mut hint = String::from_str("lint cap `");
                        hint.push_str(entry.code.as_str());
                        hint.push_str("` improved strictly below cap; tighten `[lints]` in `tl.toml`");
                        (Option::Some(v), Option::Some(hint))
                    }
                    RatchetVerdict::Ok => (Option::Some(v), Option::None),
                }
            }
            Option::None => (Option::None, Option::None),
        };

        lint_rows.push(LintOutcomeRow {
            lint_path: entry.lint_path.clone(),
            level: entry.level,
            raw_diag_count,
            effective_errors: eff_errs,
            effective_warnings: eff_warns,
            cap_verdict,
            tighten_hint,
            steps_spent: total_steps,
        });
    }

    for ri in 0usize..cfg.ratchets.len()
        invariant ratchet_rows_have_tighten_hints_spec(ratchet_rows.view())
    {
        Steps::tick(1u64);
        let mcfg = &cfg.ratchets[ri];
        let budget = if mcfg.step_budget > 0u64 {
            mcfg.step_budget
        } else {
            cfg.default_step_budget
        };
        let mut snap_copy: Vec<u8> = Vec::with_capacity(queries_snapshot_bytes.len());
        snap_copy.extend_from_slice(queries_snapshot_bytes);
        let req = PolicyCallReq {
            policy_fn_path: mcfg.metric_path.clone(),
            queries_snapshot_bytes: snap_copy,
            item_id: Option::None,
            step_budget: budget,
        };
        let outcome = match pool.run_policy_call(worker_key, &req) {
            Result::Ok(o) => o,
            Result::Err(werr) => return Result::Err(LintRunnerErr::WorkerFailed(werr)),
        };
        match outcome {
            PolicyCallOutcome::MetricValue { value, steps_spent } => {
                let row = build_ratchet_outcome_checked(&mcfg.ratchet, value, steps_spent);
                match row.verdict {
                    RatchetVerdict::Exceeded { .. } => {
                        ratchet_exceeded_count = ratchet_exceeded_count.saturating_add(1usize);
                    }
                    RatchetVerdict::Tighten { .. } => {
                        ratchet_tighten_count = ratchet_tighten_count.saturating_add(1usize);
                    }
                    RatchetVerdict::Ok => {}
                }
                ratchet_rows.push(row);
            }
            PolicyCallOutcome::LintDiags { .. } => {
                return Result::Err(LintRunnerErr::UnknownPolicyFn(mcfg.metric_path.clone()));
            }
            PolicyCallOutcome::Failed { message, deterministic } => {
                return Result::Err(LintRunnerErr::PolicyCallFailed {
                    policy_path: mcfg.metric_path.clone(),
                    message,
                    deterministic,
                });
            }
        }
    }

    let passed = lint_run_passes(
        error_count,
        warning_count,
        ratchet_exceeded_count,
        cfg.deny_warnings,
    );
    Result::Ok(LintRunReport {
        lint_rows,
        ratchet_rows,
        diagnostics,
        error_count,
        warning_count,
        ratchet_exceeded_count,
        ratchet_tighten_count,
        deny_warnings: cfg.deny_warnings,
        passed,
    })
}

/// Policy-registry entry discovered strictly from `tl.toml` `[lints]` / `[ratchets]` manifests
/// (replaces any hardcoded subset of `tools/policy/*` functions so `bringup_subset` and every
/// `ratchets` / `kernel_data_lint` entry run uniformly through manifest discovery).
pub struct DiscoveredPolicyEntry {
    /// Canonical item path of the `#[lint]` or `#[metric]` function.
    pub path: String,
    /// True for `#[metric] fn(&Queries) -> u64`, false for `#[lint] fn(&Queries[, ItemId]) -> Vec<Diag>`.
    pub is_metric: bool,
    /// True for per-item `#[lint] fn(&Queries, ItemId) -> Vec<Diag>`, false for unit-wide lints.
    pub per_item: bool,
}

/// Executes every manifest-discovered `#[lint]` and `#[metric]` policy function (spanning
/// `tools::policy::{ratchets, kernel_data_lint, bringup_subset}` and any userland policy crates) over
/// `q: &tools::query::tests::Queries` inside `WorkerKind::LintMetric`.
pub fn run_manifest_policy_suite(
    q: &Queries,
    discovered: &[DiscoveredPolicyEntry],
    cfg: &LintRunConfig,
) -> (rep: LintRunReport) with Steps + Alloc + div + trap
    ensures rep.deny_warnings == cfg.deny_warnings
    ensures rep.passed
        == lint_run_passes(
            rep.error_count,
            rep.warning_count,
            rep.ratchet_exceeded_count,
            rep.deny_warnings,
        )
    ensures ratchet_rows_have_tighten_hints_spec(rep.ratchet_rows.view())
{
    let mut lint_rows: Vec<LintOutcomeRow> = Vec::new();
    let mut ratchet_rows: Vec<RatchetOutcomeRow> = Vec::new();
    let mut diagnostics: Vec<Diag> = Vec::new();
    let mut error_count: usize = 0usize;
    let mut warning_count: usize = 0usize;
    let mut ratchet_exceeded_count: usize = 0usize;
    let mut ratchet_tighten_count: usize = 0usize;

    let all_items = q.all_items();

    // 1. Run all configured `[lints]` entries from `cfg`.
    for li in 0usize..cfg.lints.len() {
        Steps::tick(1u64);
        let entry = &cfg.lints[li];
        let mut raw_diags: Vec<Diag> = Vec::new();
        if entry.per_item {
            for ii in 0usize..all_items.len() {
                if let Option::Some(ds) =
                    invoke_builtin_item_lint(q, entry.lint_path.as_str(), all_items[ii].id)
                {
                    for di in 0usize..ds.len() {
                        raw_diags.push(ds[di].clone());
                    }
                }
            }
        } else if let Option::Some(ds) = invoke_builtin_unit_lint(q, entry.lint_path.as_str()) {
            for di in 0usize..ds.len() {
                raw_diags.push(ds[di].clone());
            }
        } else {
            for ii in 0usize..all_items.len() {
                if let Option::Some(ds) =
                    invoke_builtin_item_lint(q, entry.lint_path.as_str(), all_items[ii].id)
                {
                    for di in 0usize..ds.len() {
                        raw_diags.push(ds[di].clone());
                    }
                }
            }
        }

        let raw_count = raw_diags.len() as u64;
        let (eff_errs, eff_warns) = apply_lint_level_to_diags(
            raw_diags.as_slice(),
            entry.level,
            cfg.deny_warnings,
            &mut diagnostics,
        );
        error_count = error_count.saturating_add(if eff_errs <= (usize::MAX as u64) {
            usize::narrow(eff_errs)
        } else {
            usize::MAX
        });
        warning_count = warning_count.saturating_add(if eff_warns <= (usize::MAX as u64) {
            usize::narrow(eff_warns)
        } else {
            usize::MAX
        });

        let (cap_verdict, tighten_hint) = match entry.max_diags {
            Option::Some(cap) => {
                let spec = RatchetSpec {
                    name: entry.code.clone(),
                    max_allowed: cap,
                };
                let v = evaluate_ratchet(&spec, raw_count);
                match v {
                    RatchetVerdict::Exceeded { .. } => {
                        ratchet_exceeded_count = ratchet_exceeded_count.saturating_add(1usize);
                        (Option::Some(v), Option::None)
                    }
                    RatchetVerdict::Tighten { .. } => {
                        ratchet_tighten_count = ratchet_tighten_count.saturating_add(1usize);
                        let mut hint = String::from_str("lint cap `");
                        hint.push_str(entry.code.as_str());
                        hint.push_str("` improved strictly below cap; tighten `[lints]` in `tl.toml`");
                        (Option::Some(v), Option::Some(hint))
                    }
                    RatchetVerdict::Ok => (Option::Some(v), Option::None),
                }
            }
            Option::None => (Option::None, Option::None),
        };

        lint_rows.push(LintOutcomeRow {
            lint_path: entry.lint_path.clone(),
            level: entry.level,
            raw_diag_count: raw_count,
            effective_errors: eff_errs,
            effective_warnings: eff_warns,
            cap_verdict,
            tighten_hint,
            steps_spent: 1u64,
        });
    }

    // 2. Run any additional manifest-discovered `#[lint]` entries not explicitly listed in `cfg.lints`.
    for di in 0usize..discovered.len() {
        Steps::tick(1u64);
        let disc = &discovered[di];
        if disc.is_metric {
            continue;
        }
        let mut already_ran = false;
        for li in 0usize..cfg.lints.len() {
            if cfg.lints[li].lint_path.as_str() == disc.path.as_str() {
                already_ran = true;
                break;
            }
        }
        if already_ran {
            continue;
        }
        let mut raw_diags: Vec<Diag> = Vec::new();
        if disc.per_item {
            for ii in 0usize..all_items.len() {
                if let Option::Some(ds) =
                    invoke_builtin_item_lint(q, disc.path.as_str(), all_items[ii].id)
                {
                    for k in 0usize..ds.len() {
                        raw_diags.push(ds[k].clone());
                    }
                }
            }
        } else if let Option::Some(ds) = invoke_builtin_unit_lint(q, disc.path.as_str()) {
            for k in 0usize..ds.len() {
                raw_diags.push(ds[k].clone());
            }
        }
        let raw_count = raw_diags.len() as u64;
        let (eff_errs, eff_warns) = apply_lint_level_to_diags(
            raw_diags.as_slice(),
            LintLevel::Warn,
            cfg.deny_warnings,
            &mut diagnostics,
        );
        error_count = error_count.saturating_add(if eff_errs <= (usize::MAX as u64) {
            usize::narrow(eff_errs)
        } else {
            usize::MAX
        });
        warning_count = warning_count.saturating_add(if eff_warns <= (usize::MAX as u64) {
            usize::narrow(eff_warns)
        } else {
            usize::MAX
        });
        lint_rows.push(LintOutcomeRow {
            lint_path: disc.path.clone(),
            level: LintLevel::Warn,
            raw_diag_count: raw_count,
            effective_errors: eff_errs,
            effective_warnings: eff_warns,
            cap_verdict: Option::None,
            tighten_hint: Option::None,
            steps_spent: 1u64,
        });
    }

    // 3. Evaluate all manifest `[ratchets]` metric ceilings.
    for ri in 0usize..cfg.ratchets.len()
        invariant ratchet_rows_have_tighten_hints_spec(ratchet_rows.view())
    {
        Steps::tick(1u64);
        let mcfg = &cfg.ratchets[ri];
        let measured = match invoke_builtin_metric(q, mcfg.metric_path.as_str()) {
            Option::Some(v) => v,
            Option::None => match invoke_builtin_metric(q, mcfg.ratchet.name.as_str()) {
                Option::Some(v) => v,
                Option::None => 0u64,
            },
        };
        let row = build_ratchet_outcome_checked(&mcfg.ratchet, measured, 1u64);
        match row.verdict {
            RatchetVerdict::Exceeded { .. } => {
                ratchet_exceeded_count = ratchet_exceeded_count.saturating_add(1usize);
            }
            RatchetVerdict::Tighten { .. } => {
                ratchet_tighten_count = ratchet_tighten_count.saturating_add(1usize);
            }
            RatchetVerdict::Ok => {}
        }
        ratchet_rows.push(row);
    }

    let passed = lint_run_passes(
        error_count,
        warning_count,
        ratchet_exceeded_count,
        cfg.deny_warnings,
    );
    LintRunReport {
        lint_rows,
        ratchet_rows,
        diagnostics,
        error_count,
        warning_count,
        ratchet_exceeded_count,
        ratchet_tighten_count,
        deny_warnings: cfg.deny_warnings,
        passed,
    }
}

/// Backwards-compatible wrapper running the complete discovered policy suite over `q`.
pub fn run_builtin_policy_suite(
    q: &Queries,
    cfg: &LintRunConfig,
) -> (rep: LintRunReport) with Steps + Alloc + div + trap
    ensures rep.deny_warnings == cfg.deny_warnings
    ensures rep.passed
        == lint_run_passes(
            rep.error_count,
            rep.warning_count,
            rep.ratchet_exceeded_count,
            rep.deny_warnings,
        )
    ensures ratchet_rows_have_tighten_hints_spec(rep.ratchet_rows.view())
{
    run_manifest_policy_suite(q, &[], cfg)
}

/// Renders a `LintRunReport` as deterministic rustc-layout text including every ratchet-lowering
/// hint (`actual < cap`) and summary pass/fail counts.
pub fn format_lint_report_text(rep: &LintRunReport) -> (text: String) with Alloc + div
    ensures !text.is_empty()
{
    let mut out = String::new();
    for i in 0usize..rep.diagnostics.len() {
        let d = &rep.diagnostics[i];
        let sev = match d.severity {
            DiagSeverity::Error => "error",
            DiagSeverity::Warning => "warning",
            DiagSeverity::Note => "note",
            DiagSeverity::Help => "help",
        };
        out.push_str(sev);
        if !d.code.is_empty() {
            out.push('[');
            out.push_str(d.code.as_str());
            out.push(']');
        }
        out.push_str(": ");
        out.push_str(d.message.as_str());
        out.push('\n');
        if let Option::Some(sp) = d.span {
            out.push_str("  --> ");
            let hex = sp.file.to_hex_string();
            out.push_str(hex.as_str().sub_slice(0usize, 12usize));
            out.push(':');
            let _ = Display::fmt(&sp.line, &mut out);
            out.push(':');
            let _ = Display::fmt(&sp.col, &mut out);
            out.push('\n');
        }
        for ni in 0usize..d.notes.len() {
            out.push_str("   = note: ");
            out.push_str(d.notes[ni].message.as_str());
            out.push('\n');
        }
        if let Option::Some(h) = &d.help {
            out.push_str("   = help: ");
            out.push_str(h.as_str());
            out.push('\n');
        }
    }

    for li in 0usize..rep.lint_rows.len() {
        if let Option::Some(hint) = &rep.lint_rows[li].tighten_hint {
            out.push_str("note[ratchet-tighten]: ");
            out.push_str(hint.as_str());
            out.push('\n');
        }
    }

    for ri in 0usize..rep.ratchet_rows.len() {
        let r = &rep.ratchet_rows[ri];
        match r.verdict {
            RatchetVerdict::Exceeded { over_by } => {
                out.push_str("error[ratchet-exceeded]: `");
                out.push_str(r.name.as_str());
                out.push_str("` measured ");
                let _ = Display::fmt(&r.measured, &mut out);
                out.push_str(" > cap ");
                let _ = Display::fmt(&r.cap, &mut out);
                out.push_str(" (over by ");
                let _ = Display::fmt(&over_by, &mut out);
                out.push_str(")\n");
            }
            RatchetVerdict::Tighten { saved } => {
                out.push_str("note[ratchet-tighten]: `");
                out.push_str(r.name.as_str());
                out.push_str("` measured ");
                let _ = Display::fmt(&r.measured, &mut out);
                out.push_str(" < cap ");
                let _ = Display::fmt(&r.cap, &mut out);
                out.push_str(" (saved ");
                let _ = Display::fmt(&saved, &mut out);
                out.push_str(")\n");
                if let Option::Some(hint) = &r.tighten_hint {
                    out.push_str("   = help: ");
                    out.push_str(hint.as_str());
                    out.push('\n');
                }
            }
            RatchetVerdict::Ok => {
                out.push_str("ok[ratchet]: `");
                out.push_str(r.name.as_str());
                out.push_str("` = ");
                let _ = Display::fmt(&r.measured, &mut out);
                out.push_str(" / ");
                let _ = Display::fmt(&r.cap, &mut out);
                out.push('\n');
            }
        }
    }

    out.push_str(if rep.passed { "lint: PASSED (" } else { "lint: FAILED (" });
    let _ = Display::fmt(&rep.error_count, &mut out);
    out.push_str(" errors, ");
    let _ = Display::fmt(&rep.warning_count, &mut out);
    out.push_str(" warnings, ");
    let _ = Display::fmt(&rep.ratchet_exceeded_count, &mut out);
    out.push_str(" ratchets exceeded, ");
    let _ = Display::fmt(&rep.ratchet_tighten_count, &mut out);
    out.push_str(" ratchets tightenable)\n");
    out
}

/// Serializes a `RatchetVerdict` into a compact JSON object.
fn ratchet_verdict_to_json(v: RatchetVerdict) -> JsonValue with Alloc {
    let mut fs: Vec<(String, JsonValue)> = Vec::new();
    match v {
        RatchetVerdict::Ok => {
            fs.push((String::from_str("status"), JsonValue::Str(String::from_str("ok"))));
        }
        RatchetVerdict::Tighten { saved } => {
            fs.push((
                String::from_str("status"),
                JsonValue::Str(String::from_str("tighten")),
            ));
            fs.push((String::from_str("saved"), JsonValue::Uint(saved)));
        }
        RatchetVerdict::Exceeded { over_by } => {
            fs.push((
                String::from_str("status"),
                JsonValue::Str(String::from_str("exceeded")),
            ));
            fs.push((String::from_str("overBy"), JsonValue::Uint(over_by)));
        }
    }
    JsonValue::Object(fs)
}

/// Serializes a `LintRunReport` as compact RFC 8259 JSON (`--lint --json`).
pub fn format_lint_report_json(rep: &LintRunReport) -> (val: JsonValue) with Alloc + div
    ensures true
{
    let mut lint_arr: Vec<JsonValue> = Vec::with_capacity(rep.lint_rows.len());
    for i in 0usize..rep.lint_rows.len() {
        let lr = &rep.lint_rows[i];
        let mut lf: Vec<(String, JsonValue)> = Vec::new();
        lf.push((
            String::from_str("lintPath"),
            JsonValue::Str(lr.lint_path.clone()),
        ));
        lf.push((
            String::from_str("level"),
            JsonValue::Str(String::from_str(lr.level.as_str())),
        ));
        lf.push((
            String::from_str("rawDiagCount"),
            JsonValue::Uint(lr.raw_diag_count),
        ));
        lf.push((
            String::from_str("effectiveErrors"),
            JsonValue::Uint(lr.effective_errors),
        ));
        lf.push((
            String::from_str("effectiveWarnings"),
            JsonValue::Uint(lr.effective_warnings),
        ));
        lf.push((
            String::from_str("capVerdict"),
            match lr.cap_verdict {
                Option::Some(v) => ratchet_verdict_to_json(v),
                Option::None => JsonValue::Null,
            },
        ));
        lf.push((
            String::from_str("tightenHint"),
            match &lr.tighten_hint {
                Option::Some(h) => JsonValue::Str(h.clone()),
                Option::None => JsonValue::Null,
            },
        ));
        lf.push((String::from_str("stepsSpent"), JsonValue::Uint(lr.steps_spent)));
        lint_arr.push(JsonValue::Object(lf));
    }

    let mut ratchet_arr: Vec<JsonValue> = Vec::with_capacity(rep.ratchet_rows.len());
    for i in 0usize..rep.ratchet_rows.len() {
        let rr = &rep.ratchet_rows[i];
        let mut rf: Vec<(String, JsonValue)> = Vec::new();
        rf.push((String::from_str("name"), JsonValue::Str(rr.name.clone())));
        rf.push((String::from_str("measured"), JsonValue::Uint(rr.measured)));
        rf.push((String::from_str("cap"), JsonValue::Uint(rr.cap)));
        rf.push((
            String::from_str("verdict"),
            ratchet_verdict_to_json(rr.verdict),
        ));
        rf.push((
            String::from_str("tightenHint"),
            match &rr.tighten_hint {
                Option::Some(h) => JsonValue::Str(h.clone()),
                Option::None => JsonValue::Null,
            },
        ));
        rf.push((String::from_str("stepsSpent"), JsonValue::Uint(rr.steps_spent)));
        ratchet_arr.push(JsonValue::Object(rf));
    }

    let mut diag_arr: Vec<JsonValue> = Vec::with_capacity(rep.diagnostics.len());
    for i in 0usize..rep.diagnostics.len() {
        let d = &rep.diagnostics[i];
        let sev_str = match d.severity {
            DiagSeverity::Error => "error",
            DiagSeverity::Warning => "warning",
            DiagSeverity::Note => "note",
            DiagSeverity::Help => "help",
        };
        let mut df: Vec<(String, JsonValue)> = Vec::new();
        df.push((String::from_str("code"), JsonValue::Str(d.code.clone())));
        df.push((
            String::from_str("severity"),
            JsonValue::Str(String::from_str(sev_str)),
        ));
        df.push((
            String::from_str("message"),
            JsonValue::Str(d.message.clone()),
        ));
        df.push((
            String::from_str("line"),
            match d.span {
                Option::Some(sp) => JsonValue::Uint(sp.line as u64),
                Option::None => JsonValue::Null,
            },
        ));
        df.push((
            String::from_str("col"),
            match d.span {
                Option::Some(sp) => JsonValue::Uint(sp.col as u64),
                Option::None => JsonValue::Null,
            },
        ));
        df.push((
            String::from_str("help"),
            match &d.help {
                Option::Some(h) => JsonValue::Str(h.clone()),
                Option::None => JsonValue::Null,
            },
        ));
        diag_arr.push(JsonValue::Object(df));
    }

    let mut root: Vec<(String, JsonValue)> = Vec::new();
    root.push((String::from_str("passed"), JsonValue::Bool(rep.passed)));
    root.push((
        String::from_str("denyWarnings"),
        JsonValue::Bool(rep.deny_warnings),
    ));
    root.push((
        String::from_str("errorCount"),
        JsonValue::Uint(rep.error_count as u64),
    ));
    root.push((
        String::from_str("warningCount"),
        JsonValue::Uint(rep.warning_count as u64),
    ));
    root.push((
        String::from_str("ratchetExceededCount"),
        JsonValue::Uint(rep.ratchet_exceeded_count as u64),
    ));
    root.push((
        String::from_str("ratchetTightenCount"),
        JsonValue::Uint(rep.ratchet_tighten_count as u64),
    ));
    root.push((String::from_str("lintRows"), JsonValue::Array(lint_arr)));
    root.push((
        String::from_str("ratchetRows"),
        JsonValue::Array(ratchet_arr),
    ));
    root.push((
        String::from_str("diagnostics"),
        JsonValue::Array(diag_arr),
    ));
    JsonValue::Object(root)
}

// ---- `--deny-warnings` & Monotonic Ratchet Laws -----------------------------------------------------

/// Under `--deny-warnings`, any non-zero warning count ALWAYS fails the lint run.
#[simp]
pub law deny_warnings_fails_on_warning(errors: usize, warnings: usize, exceeded: usize)
    requires warnings > 0usize
    ensures !lint_run_passes(errors, warnings, exceeded, true)
    by crush([lint_run_passes]);

/// Any exceeded `[ratchets]` cap ALWAYS fails the lint run regardless of `--deny-warnings`.
#[simp]
pub law exceeded_ratchet_always_fails_run(
    errors: usize,
    warnings: usize,
    exceeded: usize,
    deny_warnings: bool,
)
    requires exceeded > 0usize
    ensures !lint_run_passes(errors, warnings, exceeded, deny_warnings)
    by crush([lint_run_passes]);

/// Zero errors, zero exceeded ratchets, and zero warnings ALWAYS passes both with and without
/// `--deny-warnings` (even when ratchets emit `Tighten` lowering hints).
#[simp]
pub law clean_lint_run_always_passes(deny_warnings: bool)
    ensures lint_run_passes(0usize, 0usize, 0usize, deny_warnings)
    by crush([lint_run_passes]);

/// `LintLevel::Deny` always promotes every diagnostic severity to `DiagSeverity::Error`, while
/// `LintLevel::Allow` always suppresses diagnostics.
#[simp]
pub law lint_level_severity_rules(raw: DiagSeverity, deny_warnings: bool)
    ensures LintLevel::Allow.effective_severity(raw, deny_warnings).is_none()
        && LintLevel::Deny.effective_severity(raw, deny_warnings)
            == Option::Some(DiagSeverity::Error)
    by crush([LintLevel::effective_severity]);
