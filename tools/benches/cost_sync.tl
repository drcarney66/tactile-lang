//! Tool-owned `/// cost: <spec> [<bench_path>]` doc-line synchronizer (`tools/benches/cost_sync.tl`).
//!
//! Sole tool authorized to write or update `/// cost:` doc lines across the workspace (
//! Principle 11):
//! - Renders canonical the grammar `CostLine` lines from certified `BenchRecordView` entries
//!   produced by `tools::benches::runner`:
//!     `/// cost: zero-cost; no check after proof [bench::fold_u64]`
//!     `/// cost: 3 insns; no check after proof [bench::midpoint]`
//!     `/// cost: 9 insns per probe; no check after proof [bench::find_u64]`
//! - Uses `tools::policy::kernel_data_lint::classify_cost_line` and `compiler::front::lex::parse_cost_line`
//!   so synchronization and the `error[cost-line]` policy lint share one exact grammar and verdict.
//! - Refuses to write or update a `/// cost:` line from any failing or uncertified bench record.
//! - Strips unbacked/hand-written `/// cost:` lines (`CostSyncAction::RemoveUnbacked`) while
//!   leaving all ordinary `///` complexity prose untouched.
//! - Supports `--check` (CI drift verification) and `--write` (atomic source update via
//!   `std::os::fs::write_atomic`), inserting new `/// cost:` lines in canonical outer-doc position
//!   (before `#[..]` attributes).

use compiler::front::lex::{CostLineAst, FileId, parse_cost_line};
use compiler::query::hir::ItemId;
use door::types::SourceSpan;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::trap::todo;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::fmt::{FmtError, Write};
use std::os::fs::{read_to_string, write_atomic};
use std::os::io::OsError;
use tactics_api::attrs::simp;
use tools::policy::kernel_data_lint::{CostLineCheckOutcome, classify_cost_line};
use tools::query::objects::{CostLineEntry, CostSpecView, CostUnitKind};
use tools::query::tests::{BenchRecordView, TestOutcomeView};

// ---- Canonical `CostLine` Prefix & Grammar Helpers --------------------------------------------------

/// Exact canonical prefix of every tool-owned cost doc line.
pub const COST_LINE_PREFIX: &'static str = "/// cost: ";

/// Canonical spelling of a zero-cost spec (the grammar `CostSpec`).
pub const COST_ZERO_COST_TOKEN: &'static str = "zero-cost";

/// Canonical suffix for zero post-proof checks (the grammar `CostChecks`).
pub const COST_NO_CHECK_SUFFIX: &'static str = "no check after proof";

/// Canonical singular or plural `CostUnit` token for `(count, unit)`.
pub open(pub) fn cost_unit_word(unit: CostUnitKind, count: u64) -> (word: &'static str)
    ensures !word.is_empty()
    ensures (unit == CostUnitKind::Insn && count == 1u64) ==> word == "insn"
    ensures (unit == CostUnitKind::Insn && count != 1u64) ==> word == "insns"
    ensures (unit == CostUnitKind::Step && count == 1u64) ==> word == "step"
    ensures (unit == CostUnitKind::Step && count != 1u64) ==> word == "steps"
{
    match unit {
        CostUnitKind::Insn => {
            if count == 1u64 { "insn" } else { "insns" }
        }
        CostUnitKind::Load => {
            if count == 1u64 { "load" } else { "loads" }
        }
        CostUnitKind::Store => {
            if count == 1u64 { "store" } else { "stores" }
        }
        CostUnitKind::Alloc => {
            if count == 1u64 { "alloc" } else { "allocs" }
        }
        CostUnitKind::Step => {
            if count == 1u64 { "step" } else { "steps" }
        }
    }
}

/// Canonical singular or plural check-count word (`"check"` for `1`, `"checks"` otherwise).
pub open(pub) fn cost_check_word(count: u64) -> (word: &'static str)
    ensures count == 1u64 ==> word == "check"
    ensures count != 1u64 ==> word == "checks"
{
    if count == 1u64 { "check" } else { "checks" }
}

/// Validates that `s` is a non-empty ASCII identifier (`[A-Za-z_][A-Za-z0-9_]*`, not `_` alone)
/// suitable for `per <IDENT>` in `CostSpec`.
pub open(pub) fn is_valid_cost_ident(s: &str) -> (ok: bool)
    ensures ok ==> !s.is_empty()
{
    let bs = s.as_bytes();
    if bs.len() == 0usize {
        return false;
    }
    if bs.len() == 1usize && bs[0usize] == b'_' {
        return false;
    }
    let first = bs[0usize];
    let first_ok = (b'A' <= first && first <= b'Z')
        || (b'a' <= first && first <= b'z')
        || first == b'_';
    if !first_ok {
        return false;
    }
    let mut i: usize = 1usize;
    while i < bs.len()
        invariant 1usize <= i && i <= bs.len()
        decreases bs.len() - i
    {
        let c = bs[i];
        let char_ok = (b'A' <= c && c <= b'Z')
            || (b'a' <= c && c <= b'z')
            || (b'0' <= c && c <= b'9')
            || c == b'_';
        if !char_ok {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Validates that `path` is a canonical `UsePath` (`ident (:: ident)*`) for `[<bench_path>]`.
pub fn is_valid_bench_use_path(path: &str) -> (ok: bool)
    ensures ok ==> !path.is_empty()
{
    let _ = path;
    todo()
}

/// Checks whether a `CostSpecView` is structurally well-formed:
/// - `is_zero_cost == true` requires `counts.is_empty()` and `per_unit.is_none()`;
/// - `is_zero_cost == false` requires `!counts.is_empty()` and valid `per_unit` identifier if `Some`.
pub open(pub) fn cost_spec_is_well_formed(spec: &CostSpecView) -> (ok: bool)
    ensures spec.is_zero_cost ==> (ok <==> (spec.counts.len() == 0usize && spec.per_unit.is_none()))
    ensures !spec.is_zero_cost ==> (ok ==> spec.counts.len() > 0usize)
{
    if spec.is_zero_cost {
        spec.counts.len() == 0usize && spec.per_unit.is_none()
    } else {
        if spec.counts.len() == 0usize {
            return false;
        }
        match &spec.per_unit {
            Option::Some(u) => is_valid_cost_ident(u.as_str()),
            Option::None => true,
        }
    }
}

// ---- Sync Mode, Item Binding, Planned Edits & Reports (Principle 11) --------------------------------

/// Operating mode of `cost_sync` (`--check` dry-run vs `--write` atomic source update).
pub enum CostSyncMode {
    /// Read-only drift check (exits non-zero if any source file needs insertion, update, or removal).
    CheckOnly,
    /// Atomically rewrites drifted source files in place using `std::os::fs::write_atomic`.
    WriteInPlace,
}

impl Copy for CostSyncMode {
    open(pub) fn copy(&self) -> (r: CostSyncMode)
        ensures r == *self
    {
        match self {
            CostSyncMode::CheckOnly => CostSyncMode::CheckOnly,
            CostSyncMode::WriteInPlace => CostSyncMode::WriteInPlace,
        }
    }
}

impl Clone for CostSyncMode {
    open(pub) fn clone(&self) -> (c: CostSyncMode)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CostSyncMode {
    open(pub) fn eq(&self, other: &CostSyncMode) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CostSyncMode::CheckOnly, CostSyncMode::CheckOnly)
            | (CostSyncMode::WriteInPlace, CostSyncMode::WriteInPlace) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CostSyncMode::eq]);
}

/// Binding linking a workspace item to the registered certified bench that backs its `/// cost:` line.
pub struct ItemBenchBinding {
    /// Stable HIR `ItemId` of the documented function or method.
    pub item_id: ItemId,
    /// Workspace-relative source file path containing `item_id`.
    pub file_path: String,
    /// Canonical insertion span (directly before any `#[..]` outer attributes on `item_id`,
    /// preserving the syntax rules).
    pub doc_insert_span: SourceSpan,
    /// Canonical bench path (`[bench::midpoint]`) registered in `TestOutcomeView`.
    pub bench_path: String,
}

impl Drop for ItemBenchBinding {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ItemBenchBinding { item_id: _, file_path, doc_insert_span: _, bench_path } = self;
        let _ = (file_path, bench_path);
    }
}

/// Planned action for one item's `/// cost:` line during synchronization.
pub enum CostSyncAction {
    /// Existing `/// cost:` line is valid and matches the passing certified bench measurement.
    Keep,
    /// Item is backed by a passing certified bench and has no `/// cost:` line yet; insert `rendered`.
    Insert {
        /// Canonical `/// cost: <spec> [<bench_path>]` line to insert.
        rendered: String,
    },
    /// Existing `/// cost:` line is stale or malformed; replace with `rendered` from certified bench.
    Update {
        /// Original line span to replace.
        span: SourceSpan,
        /// Replacement canonical `/// cost: <spec> [<bench_path>]` line.
        rendered: String,
    },
    /// Existing `/// cost:` line has no registered backing bench; strip it (Principle 11).
    RemoveUnbacked {
        /// Span of the unbacked or hand-written `/// cost:` line to remove.
        span: SourceSpan,
    },
    /// Backing bench exists but FAILED its certified zero-cost or instructions-retired check;
    /// `cost_sync` refuses to write or update any line from a failing bench.
    ErrorBackingBenchFailed {
        /// Canonical path of the failing backing bench.
        bench_path: String,
    },
}

impl Drop for CostSyncAction {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CostSyncAction::Keep => {}
            CostSyncAction::Insert { rendered } => {
                let _ = rendered;
            }
            CostSyncAction::Update { span: _, rendered } => {
                let _ = rendered;
            }
            CostSyncAction::RemoveUnbacked { span: _ } => {}
            CostSyncAction::ErrorBackingBenchFailed { bench_path } => {
                let _ = bench_path;
            }
        }
    }
}

impl CostSyncAction {
    /// Whether this action requires modifying a source file (`Insert`, `Update`, `RemoveUnbacked`).
    pub open(pub) fn mutates_source(&self) -> (m: bool)
        ensures m <==> (match self {
            CostSyncAction::Insert { .. }
            | CostSyncAction::Update { .. }
            | CostSyncAction::RemoveUnbacked { .. } => true,
            _ => false,
        })
    {
        match self {
            CostSyncAction::Insert { .. }
            | CostSyncAction::Update { .. }
            | CostSyncAction::RemoveUnbacked { .. } => true,
            _ => false,
        }
    }

    /// Whether this action represents a blocking failure (`ErrorBackingBenchFailed`).
    pub open(pub) fn is_error(&self) -> (e: bool)
        ensures e <==> (match self {
            CostSyncAction::ErrorBackingBenchFailed { .. } => true,
            _ => false,
        })
    {
        match self {
            CostSyncAction::ErrorBackingBenchFailed { .. } => true,
            _ => false,
        }
    }
}

/// One planned synchronization item associating a source location with its `CostSyncAction`.
pub struct CostSyncItem {
    /// Target item ID.
    pub item_id: ItemId,
    /// Workspace-relative file path.
    pub file_path: String,
    /// Planned action.
    pub action: CostSyncAction,
}

impl Drop for CostSyncItem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CostSyncItem { item_id: _, file_path, action } = self;
        let _ = (file_path, action);
    }
}

/// Failure returned by `cost_sync` formatting, planning, or file writing.
pub enum CostSyncErr {
    /// A `CostSpecView` or `bench_path` violated the grammar `CostLine` grammar.
    InvalidCostGrammar,
    /// Underlying formatting error while rendering a `/// cost:` line.
    FmtFailed(FmtError),
    /// Filesystem read or atomic write error while updating a source file.
    IoFailed(OsError),
    /// One or more backing benches failed, so `--write` refused to commit partial updates.
    FailingBenchesPresent {
        /// Number of items blocked by failing backing benches.
        failed_benches: usize,
    },
}

/// Complete report emitted by `run_cost_sync` (for `--check` CI gating and `--write` summaries).
pub struct CostSyncReport {
    /// Executed mode (`CheckOnly` or `WriteInPlace`).
    pub mode: CostSyncMode,
    /// Per-item planned or applied actions in deterministic `(file_path, item_id)` order.
    pub items: Vec<CostSyncItem>,
    /// Number of valid up-to-date `/// cost:` lines kept untouched.
    pub kept_count: usize,
    /// Number of `/// cost:` lines inserted.
    pub inserted_count: usize,
    /// Number of stale or malformed `/// cost:` lines updated.
    pub updated_count: usize,
    /// Number of unbacked/hand-written `/// cost:` lines removed.
    pub removed_count: usize,
    /// Number of items blocked by failing backing benches.
    pub failed_bench_count: usize,
    /// Number of source files atomically rewritten (`0` in `CheckOnly` mode).
    pub files_written: usize,
}

impl Drop for CostSyncReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CostSyncReport {
            mode: _,
            items,
            kept_count: _,
            inserted_count: _,
            updated_count: _,
            removed_count: _,
            failed_bench_count: _,
            files_written: _,
        } = self;
        let _ = items;
    }
}

impl CostSyncReport {
    /// True iff `--check` sees zero drift and zero failing backing benches.
    pub open(pub) fn is_clean(&self) -> (clean: bool)
        ensures clean <==> (self.inserted_count == 0usize
            && self.updated_count == 0usize
            && self.removed_count == 0usize
            && self.failed_bench_count == 0usize)
    {
        self.inserted_count == 0usize
            && self.updated_count == 0usize
            && self.removed_count == 0usize
            && self.failed_bench_count == 0usize
    }
}

// ---- Ghost Specifications (Principle 11) ------------------------------------------------------------

/// Ghost predicate: `CostSyncMode::CheckOnly` never writes any files.
pub open(pub) ghost fn check_only_writes_zero_files_spec(rep: &CostSyncReport) -> Prop {
    rep.mode == CostSyncMode::CheckOnly ==> rep.files_written == 0usize
}

/// Ghost predicate: every `Insert` or `Update` action in `items` produces a line starting with
/// `COST_LINE_PREFIX` (`"/// cost: "`).
pub open(pub) ghost fn rendered_actions_have_canonical_prefix_spec(items: Seq<CostSyncItem>) -> Prop {
    forall i: Nat {
        i < items.len() ==> match &items.index_at(i).action {
            CostSyncAction::Insert { rendered } | CostSyncAction::Update { rendered, .. } => {
                rendered.view().len() >= COST_LINE_PREFIX.view().len()
            }
            _ => true,
        }
    }
}

// ---- Canonical `CostLine` Rendering & Planning Entry Points -----------------------------------------

/// Formats a well-formed `CostSpecView` and valid `bench_path` into canonical the grammar
/// `CostLine` text (`/// cost: <spec> [<bench_path>]`, without trailing newline).
pub fn format_cost_line<W: Write>(
    spec: &CostSpecView,
    bench_path: &str,
    out: &mut W,
) -> (res: Result<(), CostSyncErr>) with W::E
    requires cost_spec_is_well_formed(spec)
    requires is_valid_bench_use_path(bench_path)
    ensures true
{
    let _ = spec;
    let _ = bench_path;
    let _ = out;
    let _ = (cost_unit_word, cost_check_word);
    todo()
}

/// Renders a canonical `/// cost: <spec> [<bench_path>]` line into an owned `String` and verifies
/// it round-trips cleanly through `compiler::front::lex::parse_cost_line`.
pub fn render_verified_cost_line(
    spec: &CostSpecView,
    bench_path: &str,
    file_id: FileId,
) -> (res: Result<String, CostSyncErr>) with Alloc
    requires cost_spec_is_well_formed(spec)
    requires is_valid_bench_use_path(bench_path)
    ensures match &res {
        Result::Ok(s) => s.len() >= COST_LINE_PREFIX.len(),
        Result::Err(_) => true,
    }
{
    let _ = (spec, bench_path, file_id);
    let _ = parse_cost_line;
    todo()
}

/// Decides the exact `CostSyncAction` for one existing `CostLineEntry` against its optional
/// `BenchRecordView` from `TestOutcomeView`, delegating status classification to
/// `tools::policy::kernel_data_lint::classify_cost_line`.
pub fn plan_action_for_existing_line(
    entry: &CostLineEntry,
    bench: Option<&BenchRecordView>,
    file_id: FileId,
) -> (res: Result<CostSyncAction, CostSyncErr>) with Alloc
    ensures match bench {
        Option::None => match &res {
            Result::Ok(CostSyncAction::RemoveUnbacked { span }) => *span == entry.span,
            _ => false,
        },
        Option::Some(b) => (!b.passed) ==> match &res {
            Result::Ok(CostSyncAction::ErrorBackingBenchFailed { .. }) => true,
            _ => false,
        },
    }
{
    let outcome = classify_cost_line(entry, bench);
    match outcome {
        CostLineCheckOutcome::Valid => Result::Ok(CostSyncAction::Keep),
        CostLineCheckOutcome::MissingBackingBench => {
            Result::Ok(CostSyncAction::RemoveUnbacked { span: entry.span })
        }
        CostLineCheckOutcome::BackingBenchFailed => {
            Result::Ok(CostSyncAction::ErrorBackingBenchFailed {
                bench_path: entry.bench_path.clone(),
            })
        }
        CostLineCheckOutcome::MalformedGrammar | CostLineCheckOutcome::StaleOrMismatchedSpec => {
            match bench {
                Option::None => Result::Ok(CostSyncAction::RemoveUnbacked { span: entry.span }),
                Option::Some(b) => {
                    if !b.passed {
                        Result::Ok(CostSyncAction::ErrorBackingBenchFailed {
                            bench_path: b.bench_path.clone(),
                        })
                    } else if !cost_spec_is_well_formed(&b.measured_spec)
                        || !is_valid_bench_use_path(b.bench_path.as_str())
                    {
                        Result::Err(CostSyncErr::InvalidCostGrammar)
                    } else {
                        match render_verified_cost_line(
                            &b.measured_spec,
                            b.bench_path.as_str(),
                            file_id,
                        ) {
                            Result::Ok(rendered) => Result::Ok(CostSyncAction::Update {
                                span: entry.span,
                                rendered,
                            }),
                            Result::Err(e) => Result::Err(e),
                        }
                    }
                }
            }
        }
    }
}

/// Computes the complete deterministic synchronization plan across all existing `CostLineEntry`
/// lines and all registered `ItemBenchBinding`s against certified `TestOutcomeView` bench records.
///
/// Ordinary `///` complexity prose doc lines never appear in `existing_lines` and are never touched.
pub fn plan_cost_sync(
    existing_lines: &[CostLineEntry],
    bindings: &[ItemBenchBinding],
    tests_view: &TestOutcomeView,
) -> (plan: Result<Vec<CostSyncItem>, CostSyncErr>) with Alloc + Steps
    ensures match &plan {
        Result::Ok(items) => rendered_actions_have_canonical_prefix_spec(items.view()),
        Result::Err(_) => true,
    }
{
    let _ = (existing_lines, bindings, tests_view);
    todo()
}

/// Applies all `Insert`, `Update`, and `RemoveUnbacked` actions for a single source file,
/// preserving line endings, non-cost `///` prose comments, and canonical outer-doc placement before
/// `#[..]` attributes.
pub fn apply_cost_sync_to_source(
    source_text: &str,
    file_actions: &[CostSyncItem],
) -> (updated: Result<String, CostSyncErr>) with Alloc + Steps
    ensures true
{
    let _ = (source_text, file_actions);
    todo()
}

/// Top-level `cost_sync` CLI entry point (`--check` or `--write`).
///
/// In `CostSyncMode::WriteInPlace`, refuses to rewrite any file if `failed_bench_count > 0`, and
/// commits each modified file crash-safely via `std::os::fs::write_atomic`.
pub fn run_cost_sync(
    mode: CostSyncMode,
    existing_lines: &[CostLineEntry],
    bindings: &[ItemBenchBinding],
    tests_view: &TestOutcomeView,
) -> (rep: Result<CostSyncReport, CostSyncErr>) with World + Alloc + Steps + div
    ensures match &rep {
        Result::Ok(r) => r.mode == mode && check_only_writes_zero_files_spec(r),
        Result::Err(_) => true,
    }
{
    let _ = (mode, existing_lines, bindings, tests_view);
    let _ = (read_to_string, write_atomic);
    todo()
}

/// Re-parses a rendered `/// cost:` payload after `COST_LINE_PREFIX` using the compiler lexer's
/// normative `parse_cost_line`, guaranteeing zero drift between `cost_sync` and
/// `--parse`.
pub fn verify_rendered_cost_line_parses(
    rendered_line: &str,
    file_id: FileId,
) -> (ast: Result<CostLineAst, CostSyncErr>) with Alloc
    ensures true
{
    let _ = (rendered_line, file_id);
    todo()
}

// ---- Structural & Grammar Laws ----------------------------------------------------------------------

/// Singular vs plural unit labels match the grammar `CostUnit` for all 5 units.
#[simp]
pub law cost_unit_singular_plural_exact()
    ensures cost_unit_word(CostUnitKind::Insn, 1u64) == "insn"
        && cost_unit_word(CostUnitKind::Insn, 3u64) == "insns"
        && cost_unit_word(CostUnitKind::Load, 1u64) == "load"
        && cost_unit_word(CostUnitKind::Load, 2u64) == "loads"
        && cost_unit_word(CostUnitKind::Store, 1u64) == "store"
        && cost_unit_word(CostUnitKind::Store, 4u64) == "stores"
        && cost_unit_word(CostUnitKind::Alloc, 1u64) == "alloc"
        && cost_unit_word(CostUnitKind::Alloc, 0u64) == "allocs"
        && cost_unit_word(CostUnitKind::Step, 1u64) == "step"
        && cost_unit_word(CostUnitKind::Step, 10u64) == "steps"
    by crush([cost_unit_word]);

/// Check-count suffix singular/plural matches the grammar `CostChecks`.
#[simp]
pub law cost_check_word_singular_plural()
    ensures cost_check_word(1u64) == "check" && cost_check_word(2u64) == "checks"
    by crush([cost_check_word]);

/// `CostSyncAction::Keep` and `CostSyncAction::ErrorBackingBenchFailed` never mutate source text.
#[simp]
pub law keep_and_error_never_mutate(bench_path: String)
    ensures !CostSyncAction::Keep.mutates_source()
        && !(CostSyncAction::ErrorBackingBenchFailed { bench_path }).mutates_source()
    by crush([CostSyncAction::mutates_source]);

/// A `CostSyncReport` is clean iff all four drift/error counters are zero.
#[simp]
pub law clean_report_has_zero_drift(r: &CostSyncReport)
    ensures r.is_clean()
        <==> (r.inserted_count == 0usize
            && r.updated_count == 0usize
            && r.removed_count == 0usize
            && r.failed_bench_count == 0usize)
    by crush([CostSyncReport::is_clean]);
