//! Stable, versioned read-only view of 5-stage test outcomes, `K_unsound` regressions,
//! `main() == v` law waivers, deterministic step budgets, zero-cost / bench measurements, and the
//! unified L9 `Queries` handle (`tools/query/tests.tl`).
//!
//! Completes the L9 `[api]` `tools/query` crate:
//! - Sits strictly in the **stable, versioned** tier (`TEST_OUTCOME_VIEW_VERSION = 1.0`,
//!   `StabilityTier::StableVersioned`).
//! - Surfaces every test result across `tests/L0_prim..L6_apps` and `tests/K_unsound`, enforcing
//!   deterministic step budgets (never wall-clock timeouts) against `tests/budgets.toml`, tracking
//!   `known_unsound_cases` and `main_law_waivers`, and recording verified zero-cost / instructions-
//!   retired bench measurements (`BenchRecordView`) that back tool-owned `/// cost:` doc lines.
//! - Defines the unified L9 read-only `Queries` facade joining `compiler::query::graph::Queries`
//!   with `ObjectView`, `CertView`, `ReceiptView`, `LeafView`, `TestOutcomeView`, and workspace
//!   crate-dependency metadata (`CrateDepEntry`) — the single `&Queries` handle passed to every
//!   userland `#[lint] fn(q: &Queries[, item: ItemId]) -> Vec<Diag>` and `#[metric] fn(q: &Queries)
//!   -> u64` in `tools/policy`, as well as `tools/lsp` and `tools/codedb`.

use crate::certs::CertView;
use crate::leaves::LeafView;
use crate::objects::{CostSpecView, ObjectView};
use crate::receipts::ReceiptView;
use compiler::query::graph::{
    AttrView, CallEdge, CallGraphView, Core0View, CoreFunView, FunModelView, HirItemView, HirView,
    ModelView, ObTable, Queries as CompilerQueries, TypeUseEdge,
};
pub use compiler::query::graph::{
    Diag, DiagNote, ItemId, Lint, LintRow, Metric, QueryModId, StabilityTier, ViewVersion, lint,
    metric,
};
use door::types::{Digest, ImageHash, SourceSpan};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::store::ObjectKey;
use tactics_api::attrs::simp;

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `TestOutcomeView` (`1.0`).
pub const TEST_OUTCOME_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- 5-Stage Feature Ladder, Oracles, `main() == v` Laws & Step Budgets -----------------------------

/// Feature-ladder tier of a test case under `tests/`.
pub enum TestSuiteTier {
    /// `tests/L0_prim`: primitives, checked arithmetic, basic control flow.
    L0Prim,
    /// `tests/L1_data`: structs, enums, slices, arrays, invariants, ownership.
    L1Data,
    /// `tests/L2_poly`: traits, laws, closures, generics, `#[dict]`.
    L2Poly,
    /// `tests/L3_proof`: `calc`, `induction`, `spec_wf`, proof obligations.
    L3Proof,
    /// `tests/L4_eff`: algebraic effects, `ctl`, handlers, `exits`, `ok_if`, `Recorder`.
    L4Eff,
    /// `tests/L5_reify`: comptime/derive, reflective `lia`/`ring`, linear tokens.
    L5Reify,
    /// `tests/L6_apps`: end-to-end applications, FFI, syscalls, linked executables.
    L6Apps,
    /// `tests/K_unsound`: known soundness hole regression fixtures (under falling ratchet).
    KUnsound,
    /// `tests/certs`: must-refuse adversarial certificate fixtures.
    CertsMustRefuse,
    /// `tests/zero_cost`: abstract-vs-handwritten zero-cost tests on certified output.
    ZeroCost,
    /// `tests/store`: content-addressed proof-store incremental caching and invalidation tests.
    Store,
    /// `tests/checker_corpus`: `KernelView` depth bounds, mutual/nested inductive corpus, and `manifest.toml`.
    CheckerCorpus,
}

impl TestSuiteTier {
    /// Canonical single-byte discriminant (`0..=11`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 11u8
    {
        match self {
            TestSuiteTier::L0Prim => 0u8,
            TestSuiteTier::L1Data => 1u8,
            TestSuiteTier::L2Poly => 2u8,
            TestSuiteTier::L3Proof => 3u8,
            TestSuiteTier::L4Eff => 4u8,
            TestSuiteTier::L5Reify => 5u8,
            TestSuiteTier::L6Apps => 6u8,
            TestSuiteTier::KUnsound => 7u8,
            TestSuiteTier::CertsMustRefuse => 8u8,
            TestSuiteTier::ZeroCost => 9u8,
            TestSuiteTier::Store => 10u8,
            TestSuiteTier::CheckerCorpus => 11u8,
        }
    }

    /// Canonical directory label under `tests/`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            TestSuiteTier::L0Prim => "L0_prim",
            TestSuiteTier::L1Data => "L1_data",
            TestSuiteTier::L2Poly => "L2_poly",
            TestSuiteTier::L3Proof => "L3_proof",
            TestSuiteTier::L4Eff => "L4_eff",
            TestSuiteTier::L5Reify => "L5_reify",
            TestSuiteTier::L6Apps => "L6_apps",
            TestSuiteTier::KUnsound => "K_unsound",
            TestSuiteTier::CertsMustRefuse => "certs",
            TestSuiteTier::ZeroCost => "zero_cost",
            TestSuiteTier::Store => "store",
            TestSuiteTier::CheckerCorpus => "checker_corpus",
        }
    }
}

impl Copy for TestSuiteTier {
    open(pub) fn copy(&self) -> (r: TestSuiteTier)
        ensures r == *self
    {
        match self {
            TestSuiteTier::L0Prim => TestSuiteTier::L0Prim,
            TestSuiteTier::L1Data => TestSuiteTier::L1Data,
            TestSuiteTier::L2Poly => TestSuiteTier::L2Poly,
            TestSuiteTier::L3Proof => TestSuiteTier::L3Proof,
            TestSuiteTier::L4Eff => TestSuiteTier::L4Eff,
            TestSuiteTier::L5Reify => TestSuiteTier::L5Reify,
            TestSuiteTier::L6Apps => TestSuiteTier::L6Apps,
            TestSuiteTier::KUnsound => TestSuiteTier::KUnsound,
            TestSuiteTier::CertsMustRefuse => TestSuiteTier::CertsMustRefuse,
            TestSuiteTier::ZeroCost => TestSuiteTier::ZeroCost,
            TestSuiteTier::Store => TestSuiteTier::Store,
            TestSuiteTier::CheckerCorpus => TestSuiteTier::CheckerCorpus,
        }
    }
}

impl Clone for TestSuiteTier {
    open(pub) fn clone(&self) -> (c: TestSuiteTier)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TestSuiteTier {
    open(pub) fn eq(&self, other: &TestSuiteTier) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([TestSuiteTier::eq, TestSuiteTier::tag]);
}

/// Expected 5-stage oracle outcome declared by a test file (`#![oracle(..)]`).
pub enum OracleExpectation {
    /// Must pass all 5 stages (parse, check, prove, strict-axiom kernel replay, native run).
    Pass {
        /// Expected native exit status (`0` by default).
        expected_exit: u8,
    },
    /// Must fail at Stage 1 (`--parse`).
    ParseErr,
    /// Must fail at Stage 2 (`--check`).
    CheckErr,
    /// Must fail Stage 3 with `error[refuted]` matching the named anchor-based `ObLabel` (zero `#k`).
    Refuted,
    /// Must fail Stage 3 with `error[unproved]`.
    Unproved,
    /// Must pass Stage 3+4 and stop on a hardware trap instruction at Stage 5 (`--run`).
    RunTrap,
    /// Compiled and run as written, or refused with no output.
    Faithful {
        /// Native exit status of the program as written.
        expected_exit: u8,
    },
    /// No stage may report `verdict=pass`.
    Rejected,
    /// Known soundness hole in `tests/K_unsound`: proved, kernel-accepted, and contradicted by native run.
    UnsoundAccepted {
        /// Native exit status contradicting the kernel-accepted `main() == v` law.
        contradicting_exit: u8,
    },
}

impl Copy for OracleExpectation {
    open(pub) fn copy(&self) -> (r: OracleExpectation)
        ensures r == *self
    {
        match self {
            OracleExpectation::Pass { expected_exit } => OracleExpectation::Pass {
                expected_exit: *expected_exit,
            },
            OracleExpectation::ParseErr => OracleExpectation::ParseErr,
            OracleExpectation::CheckErr => OracleExpectation::CheckErr,
            OracleExpectation::Refuted => OracleExpectation::Refuted,
            OracleExpectation::Unproved => OracleExpectation::Unproved,
            OracleExpectation::RunTrap => OracleExpectation::RunTrap,
            OracleExpectation::Faithful { expected_exit } => OracleExpectation::Faithful {
                expected_exit: *expected_exit,
            },
            OracleExpectation::Rejected => OracleExpectation::Rejected,
            OracleExpectation::UnsoundAccepted { contradicting_exit } => {
                OracleExpectation::UnsoundAccepted {
                    contradicting_exit: *contradicting_exit,
                }
            }
        }
    }
}

impl Clone for OracleExpectation {
    open(pub) fn clone(&self) -> (c: OracleExpectation)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for OracleExpectation {
    open(pub) fn eq(&self, other: &OracleExpectation) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (OracleExpectation::Pass { expected_exit: a }, OracleExpectation::Pass { expected_exit: b }) => {
                *a == *b
            }
            (OracleExpectation::ParseErr, OracleExpectation::ParseErr)
            | (OracleExpectation::CheckErr, OracleExpectation::CheckErr)
            | (OracleExpectation::Refuted, OracleExpectation::Refuted)
            | (OracleExpectation::Unproved, OracleExpectation::Unproved)
            | (OracleExpectation::RunTrap, OracleExpectation::RunTrap)
            | (OracleExpectation::Rejected, OracleExpectation::Rejected) => true,
            (OracleExpectation::Faithful { expected_exit: a }, OracleExpectation::Faithful { expected_exit: b }) => {
                *a == *b
            }
            (
                OracleExpectation::UnsoundAccepted { contradicting_exit: a },
                OracleExpectation::UnsoundAccepted { contradicting_exit: b },
            ) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([OracleExpectation::eq]);
}

/// Verification status of a `pass` test's `main() == v` law.
pub enum MainLawStatus {
    /// Test has no `fn main`.
    NotApplicable,
    /// `main_returns_run` / `main() == v` law proved and kernel-accepted matching native exit code.
    Proved,
    /// Explicit counted `//! MAIN_LAW: none <why>` waiver (counted by `main_law_waivers`, target `0`).
    Waived {
        /// Recorded waiver rationale.
        reason: String,
    },
    /// `pass` test with `fn main` lacks both a `main() == v` theorem and a waiver (red!).
    Missing,
}

impl Drop for MainLawStatus {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            MainLawStatus::Waived { reason } => {
                let _ = reason;
            }
            MainLawStatus::NotApplicable | MainLawStatus::Proved | MainLawStatus::Missing => {}
        }
    }
}

impl MainLawStatus {
    /// Whether this entry carries a counted `main_law_waivers` waiver.
    pub open(pub) fn is_waived(&self) -> (w: bool)
        ensures w <==> (match self {
            MainLawStatus::Waived { .. } => true,
            _ => false,
        })
    {
        match self {
            MainLawStatus::Waived { .. } => true,
            _ => false,
        }
    }
}

/// Deterministic proof step-budget check against `tests/budgets.toml`.
///
/// Budgets gate strictly on deterministic step counts (`observed_steps <= budget_steps`); wall
/// clock (`wall_ms`) is advisory telemetry only and never determines pass/fail.
pub struct StepBudgetCheck {
    /// Configured deterministic step ceiling from `tests/budgets.toml`.
    pub budget_steps: u64,
    /// Deterministic `Steps` + `KernelView::enter` steps observed during cold proving.
    pub observed_steps: u64,
    /// Advisory wall-clock duration in milliseconds (never gates pass/fail).
    pub advisory_wall_ms: u64,
}

impl StepBudgetCheck {
    /// Whether observed deterministic steps stay within `budget_steps` (independent of wall clock).
    pub open(pub) fn within_budget(self) -> (ok: bool)
        ensures ok <==> (self.observed_steps <= self.budget_steps)
    {
        self.observed_steps <= self.budget_steps
    }
}

impl Copy for StepBudgetCheck {
    open(pub) fn copy(&self) -> (r: StepBudgetCheck)
        ensures r == *self
    {
        StepBudgetCheck {
            budget_steps: self.budget_steps,
            observed_steps: self.observed_steps,
            advisory_wall_ms: self.advisory_wall_ms,
        }
    }
}

impl Clone for StepBudgetCheck {
    open(pub) fn clone(&self) -> (c: StepBudgetCheck)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete 5-stage outcome record for one test case under `tests/`.
pub struct TestCaseOutcome {
    /// Workspace-relative test file path (e.g. `"tests/L6_apps/bsearch_slice.tl"`).
    pub test_path: String,
    /// Suite tier (`L0Prim..L6Apps`, `KUnsound`, `CertsMustRefuse`, `ZeroCost`).
    pub tier: TestSuiteTier,
    /// Declared 5-stage oracle expectation.
    pub expected: OracleExpectation,
    /// True iff all 5 stages matched `expected` (including strict-axiom kernel replay).
    pub oracle_matched: bool,
    /// True iff every top-level `law` in the test was kernel-accepted as a theorem.
    pub all_laws_proved: bool,
    /// Status of the `main() == v` agreement law for tests defining `fn main`.
    pub main_law: MainLawStatus,
    /// Optional deterministic step-budget check against `tests/budgets.toml`.
    pub step_budget: Option<StepBudgetCheck>,
    /// Optional store key of the `ObjectKind::Receipt` that checked this test's proofs.
    pub receipt_key: Option<ObjectKey>,
}

impl Drop for TestCaseOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TestCaseOutcome {
            test_path,
            tier: _,
            expected: _,
            oracle_matched: _,
            all_laws_proved: _,
            main_law,
            step_budget: _,
            receipt_key: _,
        } = self;
        let _ = (test_path, main_law);
    }
}

/// One registered zero-cost test or instructions-retired bench on certified output.
///
/// Backs tool-owned `/// cost: <spec> [<bench_path>]` doc lines checked by `tools/policy/kernel_data_lint`.
pub struct BenchRecordView {
    /// Canonical bench or zero-cost test path (e.g. `"bench::midpoint"`, `"bench::find_u64"`).
    pub bench_path: String,
    /// Measured cost specification emitted by the certified-output bench harness.
    pub measured_spec: CostSpecView,
    /// Linked certified executable image hash on which this bench was measured.
    pub certified_image: ImageHash,
    /// True iff the zero-cost comparison or instructions-retired check passed on certified output.
    pub passed: bool,
}

impl Drop for BenchRecordView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BenchRecordView { bench_path, measured_spec, certified_image: _, passed: _ } = self;
        let _ = (bench_path, measured_spec);
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost recursive count of `tests/K_unsound` regression cases in `cases` (`known_unsound_cases`).
pub open(pub) ghost fn known_unsound_count_spec(cases: Seq<TestCaseOutcome>) -> Nat
    decreases cases.len()
{
    if cases.len() == 0 {
        0
    } else {
        let rest = known_unsound_count_spec(cases.subrange(1, cases.len()));
        if cases.index_at(0).tier == TestSuiteTier::KUnsound { rest + 1 } else { rest }
    }
}

/// Ghost recursive count of `MainLawStatus::Waived` entries in `cases` (`main_law_waivers`).
pub open(pub) ghost fn main_law_waiver_count_spec(cases: Seq<TestCaseOutcome>) -> Nat
    decreases cases.len()
{
    if cases.len() == 0 {
        0
    } else {
        let rest = main_law_waiver_count_spec(cases.subrange(1, cases.len()));
        if cases.index_at(0).main_law.is_waived() { rest + 1 } else { rest }
    }
}

/// Ghost predicate: every `tests/K_unsound` case carries `OracleExpectation::UnsoundAccepted`.
pub open(pub) ghost fn unsound_cases_well_formed_spec(cases: Seq<TestCaseOutcome>) -> Prop {
    forall i: Nat {
        (i < cases.len() && cases.index_at(i).tier == TestSuiteTier::KUnsound)
            ==> match cases.index_at(i).expected {
                OracleExpectation::UnsoundAccepted { .. } => true,
                _ => false,
            }
    }
}

// ---- Private Helpers for Deterministic Ordering & Well-Formedness -----------------------------------

fn cmp_bytes_lex(a: &[u8], b: &[u8]) -> Ordering {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    while i < min_len
        invariant i <= min_len
        decreases min_len - i
    {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
        i += 1usize;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

fn outcome_is_well_formed(c: &TestCaseOutcome) -> (ok: bool)
    ensures ok <==> ((c.tier == TestSuiteTier::KUnsound) ==> match c.expected {
        OracleExpectation::UnsoundAccepted { .. } => true,
        _ => false,
    })
{
    if c.tier == TestSuiteTier::KUnsound {
        match c.expected {
            OracleExpectation::UnsoundAccepted { .. } => true,
            _ => false,
        }
    } else {
        true
    }
}

// ---- `TestOutcomeView` (Stable, Versioned Read-Only Test & Bench Facade) ----------------------------

/// Stable, versioned read-only view of 5-stage test outcomes, `K_unsound` counts, `main() == v`
/// waivers, step budgets, and certified bench measurements.
pub struct TestOutcomeView {
    version: ViewVersion,
    cases: Vec<TestCaseOutcome>,
    benches: Vec<BenchRecordView>,
}

impl Drop for TestOutcomeView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TestOutcomeView { version: _, cases, benches } = self;
        let _ = (cases, benches);
    }
}

impl TestOutcomeView {
    /// Constructs an empty `TestOutcomeView` at `TEST_OUTCOME_VIEW_VERSION`.
    pub fn empty() -> (v: TestOutcomeView)
        ensures v.stability_tier().is_stable()
            && v.version() == TEST_OUTCOME_VIEW_VERSION
            && v.all_cases().len() == 0usize
            && v.all_benches().len() == 0usize
    {
        TestOutcomeView {
            version: TEST_OUTCOME_VIEW_VERSION,
            cases: Vec::new(),
            benches: Vec::new(),
        }
    }

    /// Stability tier of `TestOutcomeView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `TestOutcomeView` instance (currently `TEST_OUTCOME_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Read-only slice of all executed 5-stage test outcomes in deterministic path order.
    pub fn all_cases(&self) -> (cs: &[TestCaseOutcome])
        ensures true
    {
        self.cases.as_slice()
    }

    /// Read-only slice of all registered zero-cost tests and instructions-retired bench results.
    pub fn all_benches(&self) -> (bs: &[BenchRecordView])
        ensures true
    {
        self.benches.as_slice()
    }

    /// Looks up a registered bench or zero-cost test by canonical path (`[bench::midpoint]`).
    pub fn bench_by_path(&self, bench_path: &str) -> (b: Option<&BenchRecordView>)
        ensures match b {
            Option::Some(v) => v.bench_path.as_str() == bench_path,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.benches.len()
            invariant i <= self.benches.len()
            decreases self.benches.len() - i
        {
            if self.benches[i].bench_path.as_str() == bench_path {
                return Option::Some(&self.benches[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Count of known soundness hole cases under `tests/K_unsound` (`known_unsound_cases` metric).
    pub fn known_unsound_count(&self) -> (n: u64)
        ensures (n as Nat) == known_unsound_count_spec(self.all_cases().view())
    {
        let mut count: u64 = 0u64;
        let mut i: usize = self.cases.len();
        while i > 0usize
            invariant i <= self.cases.len()
            invariant (count as Nat)
                == known_unsound_count_spec(
                    self.cases.view().subrange(i as Nat, self.cases.view().len()),
                )
            decreases i
        {
            i -= 1usize;
            if self.cases[i].tier == TestSuiteTier::KUnsound {
                count = count + 1u64;
            }
        }
        count
    }

    /// Count of `//! MAIN_LAW: none <why>` waivers across `pass` tests (`main_law_waivers` metric).
    pub fn main_law_waiver_count(&self) -> (n: u64)
        ensures (n as Nat) == main_law_waiver_count_spec(self.all_cases().view())
    {
        let mut count: u64 = 0u64;
        let mut i: usize = self.cases.len();
        while i > 0usize
            invariant i <= self.cases.len()
            invariant (count as Nat)
                == main_law_waiver_count_spec(
                    self.cases.view().subrange(i as Nat, self.cases.view().len()),
                )
            decreases i
        {
            i -= 1usize;
            if self.cases[i].main_law.is_waived() {
                count = count + 1u64;
            }
        }
        count
    }

    /// Count of test cases failing either their 5-stage oracle or their deterministic step budget.
    pub fn failed_case_count(&self) -> (n: u64)
        ensures (n as Nat) <= self.all_cases().view().len()
    {
        let mut count: u64 = 0u64;
        let mut i: usize = 0usize;
        while i < self.cases.len()
            invariant i <= self.cases.len() && (count as Nat) <= (i as Nat)
            decreases self.cases.len() - i
        {
            let c = &self.cases[i];
            let budget_ok = match c.step_budget {
                Option::Some(sb) => sb.within_budget(),
                Option::None => true,
            };
            let main_ok = match &c.main_law {
                MainLawStatus::Missing => false,
                _ => true,
            };
            if !c.oracle_matched || !c.all_laws_proved || !budget_ok || !main_ok {
                count = count + 1u64;
            }
            i += 1usize;
        }
        count
    }

    /// Builds a stable read-only `TestOutcomeView` from test-runner outcomes and bench records.
    pub fn from_results(
        mut cases: Vec<TestCaseOutcome>,
        mut benches: Vec<BenchRecordView>,
    ) -> (view: TestOutcomeView) with Alloc + Steps
        ensures view.stability_tier().is_stable()
        ensures view.version() == TEST_OUTCOME_VIEW_VERSION
        ensures unsound_cases_well_formed_spec(view.all_cases().view())
    {
        let mut valid_cases: Vec<TestCaseOutcome> = Vec::with_capacity(cases.len());
        while let Option::Some(c) = cases.pop()
            invariant unsound_cases_well_formed_spec(valid_cases.view())
            decreases cases.len()
        {
            Steps::tick(1u64);
            if outcome_is_well_formed(&c) {
                valid_cases.push(c);
            }
        }
        // Sort test cases deterministically by `test_path`.
        let n_cases = valid_cases.len();
        let mut si: usize = 1usize;
        while si < n_cases
            invariant valid_cases.len() == n_cases
            invariant unsound_cases_well_formed_spec(valid_cases.view())
            decreases n_cases - si
        {
            let mut sj: usize = si;
            while sj > 0usize
                invariant sj <= si
                invariant valid_cases.len() == n_cases
                invariant unsound_cases_well_formed_spec(valid_cases.view())
                decreases sj
            {
                Steps::tick(1u64);
                if cmp_bytes_lex(
                    valid_cases[sj - 1usize].test_path.as_bytes(),
                    valid_cases[sj].test_path.as_bytes(),
                ) == Ordering::Greater
                {
                    valid_cases.swap(sj - 1usize, sj);
                    sj -= 1usize;
                } else {
                    break;
                }
            }
            si += 1usize;
        }
        // Sort bench records deterministically by `bench_path`.
        let n_benches = benches.len();
        let mut bi: usize = 1usize;
        while bi < n_benches
            invariant benches.len() == n_benches
            decreases n_benches - bi
        {
            let mut bj: usize = bi;
            while bj > 0usize
                invariant bj <= bi
                invariant benches.len() == n_benches
                decreases bj
            {
                Steps::tick(1u64);
                if cmp_bytes_lex(
                    benches[bj - 1usize].bench_path.as_bytes(),
                    benches[bj].bench_path.as_bytes(),
                ) == Ordering::Greater
                {
                    benches.swap(bj - 1usize, bj);
                    bj -= 1usize;
                } else {
                    break;
                }
            }
            bi += 1usize;
        }
        TestOutcomeView {
            version: TEST_OUTCOME_VIEW_VERSION,
            cases: valid_cases,
            benches,
        }
    }
}

// ---- Workspace Crate-Dependency Metadata & Unified L9 `tools::query::Queries` -----------------------

/// One declared crate dependency edge in the active workspace manifest (`tl.toml`), annotated
/// with each crate's architectural layer number `L0..L9`.
pub struct CrateDepEntry {
    /// Importing crate name (e.g. `"compiler/front"`, `"tactics"`, `"lang"`).
    pub from_crate: String,
    /// Imported crate name (e.g. `"std"`, `"pcb"`, `"seeds/bringup/std"`).
    pub to_crate: String,
    /// Architectural layer of `from_crate` (`0..=9`).
    pub from_layer: u8,
    /// Architectural layer of `to_crate` (`0..=9`).
    pub to_layer: u8,
    /// True iff this dependency is a proof-check-only `[proof] tactics` edge.
    pub is_proof_only: bool,
    /// Source span in `tl.toml` or `use` item where the dependency is declared.
    pub span: SourceSpan,
}

impl Drop for CrateDepEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CrateDepEntry {
            from_crate,
            to_crate,
            from_layer: _,
            to_layer: _,
            is_proof_only: _,
            span: _,
        } = self;
        let _ = (from_crate, to_crate);
    }
}

/// Unified L9 read-only query handle joining `compiler/query::Queries` (HIR, Core₀, models, call
/// graph, attributes) with all five build-output views (`ObjectView`, `CertView`, `ReceiptView`,
/// `LeafView`, `TestOutcomeView`) and workspace crate-dependency metadata.
///
/// This is the exact `&Queries` handle received by every userland `#[lint] fn(q: &Queries[,
/// item: ItemId]) -> Vec<Diag>` and `#[metric] fn(q: &Queries) -> u64` in `tools/policy`, as well
/// as `tools/lsp` and `tools/codedb`. Raw ASTs and mutable arenas are never reachable here.
pub struct Queries {
    compiler: CompilerQueries,
    objects: ObjectView,
    certs: CertView,
    receipts: ReceiptView,
    leaves: LeafView,
    tests: TestOutcomeView,
    workspace_deps: Vec<CrateDepEntry>,
}

impl Drop for Queries {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Queries { compiler, objects, certs, receipts, leaves, tests, workspace_deps } = self;
        let _ = (compiler, objects, certs, receipts, leaves, tests, workspace_deps);
    }
}

impl Queries {
    /// Assembles the unified L9 `Queries` handle from `compiler/query::Queries` and all five
    /// build-output views.
    pub fn new(
        compiler: CompilerQueries,
        objects: ObjectView,
        certs: CertView,
        receipts: ReceiptView,
        leaves: LeafView,
        tests: TestOutcomeView,
        workspace_deps: Vec<CrateDepEntry>,
    ) -> (q: Queries)
        ensures !q.hir().stability_tier().is_stable()
            && q.core().stability_tier().is_stable()
            && q.model().stability_tier().is_stable()
            && q.graph().stability_tier().is_stable()
            && q.attrs().stability_tier().is_stable()
            && q.objects().stability_tier().is_stable()
            && q.certs().stability_tier().is_stable()
            && q.receipts().stability_tier().is_stable()
            && q.leaves().stability_tier().is_stable()
            && q.tests().stability_tier().is_stable()
    {
        Queries { compiler, objects, certs, receipts, leaves, tests, workspace_deps }
    }

    /// Borrows the underlying L7 `compiler/query::Queries` handle.
    pub fn compiler(&self) -> (c: &CompilerQueries)
        ensures true
    {
        &self.compiler
    }

    /// Borrows the unstable compiler-tier `HirView`.
    pub fn hir(&self) -> (v: &HirView)
        ensures !v.stability_tier().is_stable()
    {
        self.compiler.hir()
    }

    /// Borrows the stable, versioned `Core0View`.
    pub fn core(&self) -> (v: &Core0View)
        ensures v.stability_tier().is_stable()
    {
        self.compiler.core()
    }

    /// Borrows the stable, versioned `ModelView`.
    pub fn model(&self) -> (v: &ModelView)
        ensures v.stability_tier().is_stable()
    {
        self.compiler.model()
    }

    /// Borrows the stable, versioned whole-program `CallGraphView`.
    pub fn graph(&self) -> (v: &CallGraphView)
        ensures v.stability_tier().is_stable()
    {
        self.compiler.graph()
    }

    /// Borrows the stable, versioned resolved `AttrView`.
    pub fn attrs(&self) -> (v: &AttrView)
        ensures v.stability_tier().is_stable()
    {
        self.compiler.attrs()
    }

    /// Borrows the stable, versioned `ObjectView` (objects, images, residual checks, `/// cost:` lines).
    pub fn objects(&self) -> (v: &ObjectView)
        ensures v.stability_tier().is_stable()
    {
        &self.objects
    }

    /// Borrows the stable, versioned `CertView` (function/program certs, `dropped_passes`).
    pub fn certs(&self) -> (v: &CertView)
        ensures v.stability_tier().is_stable()
    {
        &self.certs
    }

    /// Borrows the stable, versioned `ReceiptView` (checker verification receipts & evictions).
    pub fn receipts(&self) -> (v: &ReceiptView)
        ensures v.stability_tier().is_stable()
    {
        &self.receipts
    }

    /// Borrows the stable, versioned `LeafView` (checker-attributed proof leaves & `unproved_laws`).
    pub fn leaves(&self) -> (v: &LeafView)
        ensures v.stability_tier().is_stable()
    {
        &self.leaves
    }

    /// Borrows the stable, versioned `TestOutcomeView` (5-stage tests, `K_unsound`, benches).
    pub fn tests(&self) -> (v: &TestOutcomeView)
        ensures v.stability_tier().is_stable()
    {
        &self.tests
    }

    /// Read-only slice of declared workspace crate dependency edges (`L0..L9` layer audit).
    pub fn workspace_deps(&self) -> (ds: &[CrateDepEntry])
        ensures true
    {
        self.workspace_deps.as_slice()
    }

    /// Name of the active crate (`self.hir().crate_name()`).
    pub fn crate_name(&self) -> (name: &str)
        ensures name.view() == self.hir().crate_name().view()
    {
        self.compiler.crate_name()
    }

    /// Content-addressed BLAKE3 source digest of the active crate.
    pub fn crate_source_hash(&self) -> (h: Digest)
        ensures h == self.hir().crate_source_hash()
    {
        self.compiler.crate_source_hash()
    }

    /// Read-only slice of all resolved items in the crate.
    pub fn all_items(&self) -> (xs: &[HirItemView])
        ensures xs.view().len() == self.hir().all_items().view().len()
    {
        self.compiler.all_items()
    }

    /// Looks up the read-only `HirItemView` for stable `ItemId`.
    pub fn item(&self, id: ItemId) -> (it: Option<&HirItemView>)
        ensures match it {
            Option::Some(v) => v.id == id,
            Option::None => true,
        }
    {
        self.compiler.item(id)
    }

    /// Looks up the stable Core₀ view of `item`, if `item` elaborates to a Core₀ function.
    pub fn core_fun(&self, item: ItemId) -> (f: Option<&CoreFunView>)
        ensures match f {
            Option::Some(v) => v.item_id == Option::Some(item),
            Option::None => true,
        }
    {
        self.compiler.core_fun(item)
    }

    /// Looks up the emitted proof-model view of `item`.
    pub fn fun_model(&self, item: ItemId) -> (m: Option<&FunModelView>)
        ensures match m {
            Option::Some(v) => v.item_id == item,
            Option::None => true,
        }
    {
        self.compiler.fun_model(item)
    }

    /// Borrows the complete location-sorted, `#k`-free `ObTable`.
    pub fn obligations(&self) -> (t: &ObTable)
        ensures t.len() == self.model().obligations().len()
    {
        self.compiler.obligations()
    }

    /// Convenience shortcut for `self.graph().callers(item)`.
    pub fn callers(&self, item: ItemId) -> (es: Vec<CallEdge>) with Alloc
        ensures es.len() <= self.graph().call_edge_count()
    {
        self.compiler.callers(item)
    }

    /// Convenience shortcut for `self.graph().callees(item)`.
    pub fn callees(&self, item: ItemId) -> (es: Vec<CallEdge>) with Alloc
        ensures es.len() <= self.graph().call_edge_count()
    {
        self.compiler.callees(item)
    }

    /// Convenience shortcut for `self.graph().type_users(ty_item)`.
    pub fn type_users(&self, ty_item: ItemId) -> (es: Vec<TypeUseEdge>) with Alloc
        ensures es.len() <= self.graph().type_use_edge_count()
    {
        self.compiler.type_users(ty_item)
    }

    /// Convenience shortcut checking whether `item` carries resolved library attribute `attr_item`.
    pub fn has_library_attr(&self, item: ItemId, attr_item: ItemId) -> (yes: bool)
        ensures true
    {
        self.compiler.has_library_attr(item, attr_item)
    }

    /// Convenience shortcut checking whether `item` lies in the kernel-eval closure.
    pub fn is_kernel_data_reachable(&self, item: ItemId) -> (yes: bool)
        ensures true
    {
        self.compiler.is_kernel_data_reachable(item)
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `TestOutcomeView` always advertises the stable, versioned tier.
#[simp]
pub law test_outcome_view_is_stable(v: &TestOutcomeView)
    ensures v.stability_tier().is_stable()
    by crush([TestOutcomeView::stability_tier::ensures(v)]);

/// Deterministic step-budget evaluation depends exclusively on `observed_steps <= budget_steps`,
/// never on advisory wall-clock milliseconds.
#[simp]
pub law step_budget_independent_of_wall_clock(b: u64, obs: u64, w1: u64, w2: u64)
    ensures (StepBudgetCheck { budget_steps: b, observed_steps: obs, advisory_wall_ms: w1 }).within_budget()
        == (StepBudgetCheck { budget_steps: b, observed_steps: obs, advisory_wall_ms: w2 }).within_budget()
    by crush([StepBudgetCheck::within_budget]);

/// `tools::query::Queries` preserves exact stability tiers: only `HirView` is unstable while all
/// four stable compiler views and all five build-output views are stable and versioned.
pub law tools_queries_stability_tiers(q: &Queries)
    ensures !q.hir().stability_tier().is_stable()
        && q.core().stability_tier().is_stable()
        && q.model().stability_tier().is_stable()
        && q.graph().stability_tier().is_stable()
        && q.attrs().stability_tier().is_stable()
        && q.objects().stability_tier().is_stable()
        && q.certs().stability_tier().is_stable()
        && q.receipts().stability_tier().is_stable()
        && q.leaves().stability_tier().is_stable()
        && q.tests().stability_tier().is_stable()
    by crush([
        Queries::hir::ensures(q),
        Queries::core::ensures(q),
        Queries::model::ensures(q),
        Queries::graph::ensures(q),
        Queries::attrs::ensures(q),
        Queries::objects::ensures(q),
        Queries::certs::ensures(q),
        Queries::receipts::ensures(q),
        Queries::leaves::ensures(q),
        Queries::tests::ensures(q),
    ]);
