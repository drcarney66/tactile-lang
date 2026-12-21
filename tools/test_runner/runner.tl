//! 5-stage oracle test runner with deterministic step budgets, `main() == N` enforcement, and
//! supervised external kernel replay (`tools/test_runner/runner.tl`).
//!
//! Part of L9 userland tooling:
//! - Discovers and executes all tests across the 5-stage feature ladder `tests/L0_prim..L6_apps`,
//!   known-hole regressions `tests/K_unsound`, must-refuse certificates `tests/certs`,
//!   zero-cost tests `tests/zero_cost`, proof-store invalidation tests `tests/store`, and
//!   checker corpus fixtures `tests/checker_corpus` (including `tests/checker_corpus/manifest.toml`).
//! - Parses inner test-metadata attributes:
//!   - `#![oracle(pass)]`
//!   - `#![oracle(parse_err)]`
//!   - `#![oracle(check_err("code"))]`
//!   - `#![oracle(refuted("scope.kind(anchor)"))]`
//!   - `#![oracle(unproved("scope.kind(anchor)"))]`
//!   - `#![oracle(run_trap)]`
//!   - `#![oracle(unsound_accepted)]` (permitted strictly in `tests/K_unsound`)
//!   - `#![run(N)]` (expected native exit status `N: u8`, defaulting to `0u8`)
//! - Refuses any `#k` positional ordinal in `refuted("..")` or `unproved("..")` anchor strings
//!   (`door::types::has_no_hash_ordinal`).
//! - Executes all 5 stages strictly in order:
//!   1. Stage 1 (`--parse`): syntax lexing & LL(2)+Pratt parsing.
//!   2. Stage 2 (`--check`): 8 pre-proving gates (`compiler::front::check8`), matching `"code"`.
//!   3. Stage 3 (`--prove`): cold proving with `--proof-store ""` (so `TL_PROOF_STORE` never skews
//!      cold step counts), matching exact `--leaves` obligation anchors for `refuted`/`unproved`,
//!      and gating strictly on deterministic `tests/budgets.toml` step counts (never wall clock).
//!   4. Stage 4 (supervised kernel replay): runs `tcb::checker::precheck::precheck_closed_stream`
//!      and `tcb::checker::supervisor::supervise_checker` (`WIFEXITED`-first, strict `{propext,
//!      Quot.sound}` structured-name axiom policy, `CheckMode::FreshProcess` only — never
//!      `--skip-replay`, never `--allow-any-axioms`, never resident server).
//!   5. Stage 5 (native run): executes the linked binary via `std::tools::proc::run_supervised`,
//!      verifying exit `N` for `pass`, hardware trap for `run_trap`, and contradicting exit for
//!      `unsound_accepted`.
//! - Enforces `main() == N` (`main_returns_run`) theorems on every `pass` test defining `fn main`
//!   with **zero uncounted waivers** (`main_law_waivers` cap `0` in Tactile), and
//!   enforces the falling `known_unsound_cases` ratchet across `tests/K_unsound`.
//! - Produces a stable `tools::query::tests::TestOutcomeView` for `tools/policy` and `tools/codedb`.

use compiler::driver::leaves::LeafCheckerStatus;
use door::types::has_no_hash_ordinal;
use kernel::receipts::{CheckMode, GateKind, SupervisedExitClass, receipt_satisfies_gate};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::reflect::{AttrErr, Attribute, ModDecl};
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::os::fs::{r#exists, read_to_string, remove_file};
use std::os::io::{EINVAL, OsError};
use std::os::time::Duration;
use std::tools::proc::{ProcError, ProcSpec, ProcVerdict, run_supervised};
use tactics_api::attrs::simp;
use tcb::checker::precheck::{PinnedBaseSpec, PrecheckErr, PrecheckHeap, precheck_closed_stream};
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, ResourceLimits, SuperviseReject, SupervisedAccept, SupervisorOs,
    supervise_checker,
};
use tools::benches::runner::MachineCalibration;
use tools::policy::ratchets::{RatchetSpec, RatchetVerdict, evaluate_ratchet};
use tools::query::objects::TargetArchKind;
use tools::query::tests::{
    BenchRecordView, MainLawStatus, OracleExpectation, StepBudgetCheck, TestCaseOutcome,
    TestOutcomeView, TestSuiteTier, known_unsound_count_spec, main_law_waiver_count_spec,
};

// ---- Runner Constants & Policy Defaults -------------------------------------------------------------

/// Default `main_law_waivers` ratchet ceiling in Tactile (`0` waivers allowed).
pub const MAIN_LAW_WAIVERS_CAP: u64 = 0u64;

/// Default per-test cold proof step budget when no explicit override appears in `tests/budgets.toml`.
pub const DEFAULT_TEST_STEP_BUDGET: u64 = 250_000u64;

/// Default wall-clock watchdog per single test case (`20 s`).
pub const DEFAULT_SINGLE_TEST_TIMEOUT_SECS: u64 = 20u64;

/// Canonical path to the deterministic proof step budgets & ratchets manifest.
pub const DEFAULT_BUDGETS_TOML_PATH: &'static str = "tests/budgets.toml";

/// POSIX signals indicating a synchronous hardware trap instruction (`SIGTRAP=5`, `SIGILL=4`,
/// `SIGABRT=6`, `SIGFPE=8`, `SIGBUS=10`, `SIGSEGV=11` depending on target ISA/OS trap lowering).
pub const SIG_ILL: u8 = 4u8;
/// POSIX `SIGTRAP` (`5`, AArch64 `brk` / x86-64 `int3` trap stop).
pub const SIG_TRAP: u8 = 5u8;

// ---- Parsed Inner Test Attributes (`#![oracle(..)]`, `#![run(N)]`) ----------------------------------

/// Rich parsed `#![oracle(..)]` specification including diagnostic codes and `#k`-free anchors.
pub enum ParsedOracleAttr {
    /// `#![oracle(pass)]`: passes all 5 stages; native exit matches `#![run(N)]` (default `0`).
    Pass,
    /// `#![oracle(parse_err)]`: fails at Stage 1 (`--parse`).
    ParseErr,
    /// `#![oracle(check_err("code"))]`: fails at Stage 2 (`--check`) with exact kebab-case `code`.
    CheckErr {
        /// Expected kebab-case diagnostic code (e.g. `"clause-order"`, `"div-in-law"`).
        code: String,
    },
    /// `#![oracle(refuted("scope.kind(anchor)"))]`: fails Stage 3 with `error[refuted]` matching
    /// the exact `--leaves` display name `anchor` (strictly zero `#k` positional ordinals).
    Refuted {
        /// Anchor-based `ObLabel` string matched against `--leaves` output (zero `#k`).
        anchor: String,
    },
    /// `#![oracle(unproved("scope.kind(anchor)"))]`: fails Stage 3 with `error[unproved]` matching
    /// the exact `--leaves` display name `anchor` (strictly zero `#k` positional ordinals).
    Unproved {
        /// Anchor-based `ObLabel` string matched against `--leaves` output (zero `#k`).
        anchor: String,
    },
    /// `#![oracle(run_trap)]`: passes Stages 1–4 and halts on a hardware trap at Stage 5.
    RunTrap,
    /// `#![oracle(faithful)]`: compiled and run as written (`#![run(N)]`), or refused with no output.
    Faithful,
    /// `#![oracle(rejected)]`: no stage may report `verdict=pass`.
    Rejected,
    /// `#![oracle(unsound_accepted)]`: strictly for `tests/K_unsound` — proved, kernel-accepted,
    /// and contradicted by the native `#![run(N)]` exit status.
    UnsoundAccepted,
}

impl Drop for ParsedOracleAttr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ParsedOracleAttr::CheckErr { code } => {
                let _ = code;
            }
            ParsedOracleAttr::Refuted { anchor } => {
                let _ = anchor;
            }
            ParsedOracleAttr::Unproved { anchor } => {
                let _ = anchor;
            }
            ParsedOracleAttr::Pass
            | ParsedOracleAttr::ParseErr
            | ParsedOracleAttr::RunTrap
            | ParsedOracleAttr::Faithful
            | ParsedOracleAttr::Rejected
            | ParsedOracleAttr::UnsoundAccepted => {}
        }
    }
}

impl ParsedOracleAttr {
    /// Projects this parsed attribute plus `#![run(N)]` exit value to `tools::query::tests::OracleExpectation`.
    pub open(pub) fn to_expectation(&self, run_exit: u8) -> (exp: OracleExpectation)
        ensures match self {
            ParsedOracleAttr::Pass => exp == OracleExpectation::Pass { expected_exit: run_exit },
            ParsedOracleAttr::ParseErr => exp == OracleExpectation::ParseErr,
            ParsedOracleAttr::CheckErr { .. } => exp == OracleExpectation::CheckErr,
            ParsedOracleAttr::Refuted { .. } => exp == OracleExpectation::Refuted,
            ParsedOracleAttr::Unproved { .. } => exp == OracleExpectation::Unproved,
            ParsedOracleAttr::RunTrap => exp == OracleExpectation::RunTrap,
            ParsedOracleAttr::Faithful => exp == OracleExpectation::Faithful { expected_exit: run_exit },
            ParsedOracleAttr::Rejected => exp == OracleExpectation::Rejected,
            ParsedOracleAttr::UnsoundAccepted => {
                exp == OracleExpectation::UnsoundAccepted { contradicting_exit: run_exit }
            }
        }
    {
        match self {
            ParsedOracleAttr::Pass => OracleExpectation::Pass { expected_exit: run_exit },
            ParsedOracleAttr::ParseErr => OracleExpectation::ParseErr,
            ParsedOracleAttr::CheckErr { .. } => OracleExpectation::CheckErr,
            ParsedOracleAttr::Refuted { .. } => OracleExpectation::Refuted,
            ParsedOracleAttr::Unproved { .. } => OracleExpectation::Unproved,
            ParsedOracleAttr::RunTrap => OracleExpectation::RunTrap,
            ParsedOracleAttr::Faithful => OracleExpectation::Faithful { expected_exit: run_exit },
            ParsedOracleAttr::Rejected => OracleExpectation::Rejected,
            ParsedOracleAttr::UnsoundAccepted => {
                OracleExpectation::UnsoundAccepted { contradicting_exit: run_exit }
            }
        }
    }

    /// Validates that any `refuted("..")` or `unproved("..")` anchor is non-empty and contains
    /// zero `#k` positional ordinals.
    pub open(pub) ghost fn anchor_is_valid_spec(&self) -> Prop {
        match self {
            ParsedOracleAttr::CheckErr { code } => code.view().len() > 0,
            ParsedOracleAttr::Refuted { anchor } | ParsedOracleAttr::Unproved { anchor } => {
                anchor.view().len() > 0 && has_no_hash_ordinal(anchor.view())
            }
            _ => true,
        }
    }
}

/// Inner test-oracle metadata attribute `#![oracle(..)]` (closed-attr).
#[attribute(oracle)]
pub struct OracleAttr;

impl Attribute for OracleAttr {
    type On = ModDecl;
    effect E = div + trap;
    fn check(&self, _m: &ModDecl) -> Result<(), AttrErr> with div + trap { Result::Ok(()) }
}

/// Inner test-exit metadata attribute `#![run(N)]` (closed-attr).
#[attribute(run)]
pub struct RunAttr;

impl Attribute for RunAttr {
    type On = ModDecl;
    effect E = div + trap;
    fn check(&self, _m: &ModDecl) -> Result<(), AttrErr> with div + trap { Result::Ok(()) }
}

/// Complete test metadata header parsed from a test source file's top inner attributes.
pub struct TestFileHeader {
    /// Workspace-relative path (e.g. `"tests/L6_apps/bsearch_slice.tl"`).
    pub test_path: String,
    /// Suite tier inferred from directory prefix (`L0_prim..L6_apps`, `K_unsound`, `certs`, `zero_cost`, `store`, `checker_corpus`).
    pub tier: TestSuiteTier,
    /// Parsed `#![oracle(..)]` attribute.
    pub oracle: ParsedOracleAttr,
    /// Expected native exit status from `#![run(N)]` (`0u8` when omitted).
    pub expected_run_exit: u8,
    /// True when the test defines an executable `fn main`.
    pub defines_main: bool,
    /// True when the test declares a `pub law main_returns_run` (or `main() == N` agreement law).
    pub has_main_returns_run_law: bool,
    /// True if any uncounted or forbidden `main_law` waiver comment/attribute appeared in the file.
    pub has_uncounted_waiver: bool,
}

impl Drop for TestFileHeader {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TestFileHeader {
            test_path,
            tier: _,
            oracle,
            expected_run_exit: _,
            defines_main: _,
            has_main_returns_run_law: _,
            has_uncounted_waiver: _,
        } = self;
        let _ = (test_path, oracle);
    }
}

/// Error raised while parsing `#![oracle(..)]` / `#![run(N)]` metadata on a test file.
pub enum HeaderParseErr {
    /// Test file omitted mandatory `#![oracle(..)]` inner attribute.
    MissingOracleAttr,
    /// Test file declared more than one `#![oracle(..)]` inner attribute.
    DuplicateOracleAttr,
    /// Unknown `#![oracle(..)]` variant or malformed argument list.
    MalformedOracleAttr,
    /// `refuted("..")` or `unproved("..")` anchor contained a forbidden `#k` positional ordinal.
    HashOrdinalForbiddenInAnchor,
    /// `unsound_accepted` appeared outside `tests/K_unsound`, or `tests/K_unsound` used another oracle.
    UnsoundOracleTierMismatch,
    /// `#![run(N)]` carried an out-of-range integer (`> 255`) or malformed syntax.
    MalformedRunAttr,
    /// File could not be read from disk.
    IoFailed(OsError),
}

// ---- `tests/budgets.toml` Manifest, 5-Stage Results & Runner Config ---------------------------------

/// Per-tier deterministic cold step ceilings parsed from `[L0_prim]..[checker_corpus]` in `tests/budgets.toml`.
pub struct TierBudgetSpec {
    pub median_law_steps: u64,
    pub max_law_steps: u64,
    pub max_file_steps: u64,
}

/// Parsed `tests/budgets.toml` manifest governing deterministic step budgets and test-tree ratchets.
/// Single authoritative schema for both `test_runner` and `tools/policy`.
pub struct BudgetsManifest {
    /// Per-test deterministic cold proof step budget (`test_path -> max_steps`).
    pub per_test_step_budgets: HashMap<String, u64>,
    /// Per-tier step ceilings (`"L0_prim".."checker_corpus"` -> `TierBudgetSpec`).
    pub tier_budgets: HashMap<String, TierBudgetSpec>,
    /// Default step budget applied to any test not listed explicitly in `per_test_step_budgets`.
    pub default_step_budget: u64,
    /// Top-level median law step ceiling (`median_law_steps`).
    pub median_law_steps: u64,
    /// Top-level single-law step ceiling (`max_law_steps`).
    pub max_law_steps: u64,
    /// Top-level per-file total step ceiling (`max_file_steps`).
    pub max_file_steps: u64,
    /// Hard wall timeout per test file in seconds (`single_test_timeout_secs`).
    pub single_test_timeout_secs: u64,
    /// Advisory median law microseconds (telemetry only, never gates pass/fail).
    pub advisory_median_law_us: u64,
    /// Monotonic `[ratchets] known_unsound_cases` ceiling (never rises; lowers as holes close).
    pub known_unsound_cap: u64,
    /// Monotonic `[ratchets] main_law_waivers` ceiling (`0` in Tactile).
    pub main_law_waivers_cap: u64,
    /// Monotonic `[ratchets] dropped_passes` ceiling (`0` in Tactile).
    pub dropped_passes_cap: u64,
    /// Monotonic `[ratchets] std_known_codegen_errors` ceiling (`0` in Tactile).
    pub std_known_codegen_errors_cap: u64,
    /// Monotonic `[ratchets] unproved_laws` ceiling (`0` in Tactile).
    pub unproved_laws_cap: u64,
    /// Optional host machine steps-to-microseconds calibration for advisory timing output only.
    pub calibration: Option<MachineCalibration>,
}

impl Drop for BudgetsManifest {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BudgetsManifest {
            per_test_step_budgets,
            tier_budgets,
            default_step_budget: _,
            median_law_steps: _,
            max_law_steps: _,
            max_file_steps: _,
            single_test_timeout_secs: _,
            advisory_median_law_us: _,
            known_unsound_cap: _,
            main_law_waivers_cap: _,
            dropped_passes_cap: _,
            std_known_codegen_errors_cap: _,
            unproved_laws_cap: _,
            calibration,
        } = self;
        let _ = (per_test_step_budgets, tier_budgets, calibration);
    }
}

impl BudgetsManifest {
    /// Returns the deterministic step ceiling for `test_path` (explicit override or default).
    pub fn step_budget_for(&self, test_path: &str) -> (budget: u64)
        ensures budget > 0u64 || self.default_step_budget == 0u64
    {
        let mut found: Option<u64> = Option::None;
        self.per_test_step_budgets.for_each(|k: &String, v: &u64| {
            if k.as_str() == test_path && *v > 0u64 {
                found = Option::Some(*v);
            }
        });
        match found {
            Option::Some(b) => b,
            Option::None => {
                let mut tier_found: Option<u64> = Option::None;
                if let Option::Some(tier) = infer_tier_from_path(test_path) {
                    let tier_name = tier.as_str();
                    self.tier_budgets.for_each(|tk: &String, spec: &TierBudgetSpec| {
                        if tk.as_str() == tier_name && spec.max_file_steps > 0u64 {
                            tier_found = Option::Some(spec.max_file_steps);
                        }
                    });
                }
                match tier_found {
                    Option::Some(tb) => tb,
                    Option::None => self.default_step_budget,
                }
            }
        }
    }
}

/// Exact stage (1..5) at which a test execution stopped or failed.
pub enum TestStage {
    /// Stage 1: `--parse` (lexing and LL(2)+Pratt syntax check).
    Stage1Parse,
    /// Stage 2: `--check` (resolution, types, borrows, and 8 pre-proving gates).
    Stage2Check,
    /// Stage 3: `--prove` (cold proving with `--proof-store ""`, anchor match, step budget).
    Stage3Prove,
    /// Stage 4: supervised external kernel replay (`precheck` + `supervise_checker`, strict 2-axiom).
    Stage4KernelReplay,
    /// Stage 5: native binary execution (`std::tools::proc::run_supervised`, `#![run(N)]` check).
    Stage5NativeRun,
}

impl TestStage {
    /// Canonical stage number (`1..=5`).
    pub open(pub) fn number(self) -> (n: u8)
        ensures 1u8 <= n && n <= 5u8
    {
        match self {
            TestStage::Stage1Parse => 1u8,
            TestStage::Stage2Check => 2u8,
            TestStage::Stage3Prove => 3u8,
            TestStage::Stage4KernelReplay => 4u8,
            TestStage::Stage5NativeRun => 5u8,
        }
    }
}

impl Copy for TestStage {
    open(pub) fn copy(&self) -> (r: TestStage)
        ensures r == *self
    {
        match self {
            TestStage::Stage1Parse => TestStage::Stage1Parse,
            TestStage::Stage2Check => TestStage::Stage2Check,
            TestStage::Stage3Prove => TestStage::Stage3Prove,
            TestStage::Stage4KernelReplay => TestStage::Stage4KernelReplay,
            TestStage::Stage5NativeRun => TestStage::Stage5NativeRun,
        }
    }
}

impl Clone for TestStage {
    open(pub) fn clone(&self) -> (c: TestStage)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TestStage {
    open(pub) fn eq(&self, other: &TestStage) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().number() == other.copy().number()
    }
    law eq_spec(a, b) by crush([TestStage::eq, TestStage::number]);
}

/// Specific reason a single test case failed its 5-stage oracle, `main_returns_run`, step budget,
/// or strict supervised replay check.
pub enum TestFailureReason {
    /// Header `#![oracle(..)]` / `#![run(N)]` metadata failed parsing or validation.
    HeaderInvalid(HeaderParseErr),
    /// Execution reached an unexpected stage relative to the declared `#![oracle(..)]`.
    OracleStageMismatch {
        /// Stage where execution terminated or diverged from the oracle.
        stage: TestStage,
        /// Human-readable mismatch detail.
        detail: String,
    },
    /// `check_err("code")` failed Stage 2, but emitted a different diagnostic code.
    CheckErrCodeMismatch {
        /// Expected kebab-case diagnostic code.
        expected_code: String,
        /// Observed diagnostic codes from `--check`.
        observed_codes: Vec<String>,
    },
    /// `refuted("anchor")` or `unproved("anchor")` matched zero obligations in `--leaves` output
    /// (the syntax rules: an oracle matching no obligation is an error).
    AnchorNotMatched {
        /// Expected `#k`-free `ObLabel` anchor.
        expected_anchor: String,
    },
    /// A top-level `law` in a `pass` test was not admitted as a kernel theorem.
    UnprovedTopLevelLaw {
        /// Offending law path.
        law_path: String,
        /// Observed leaf status (`open`, `unproved`, `prover`, etc.).
        status: LeafCheckerStatus,
    },
    /// `pass` test defines `fn main` without a proved `main() == N` (`main_returns_run`) theorem.
    MissingMainReturnsRunLaw,
    /// `pass` test attempted to use an uncounted or disallowed `main_law` waiver (cap is `0`).
    UncountedMainLawWaiver,
    /// Cold proof deterministic step count exceeded `tests/budgets.toml` (`observed > budget`).
    StepBudgetExceeded {
        /// Deterministic ceiling from `tests/budgets.toml`.
        budget_steps: u64,
        /// Deterministic steps observed with `--proof-store ""`.
        observed_steps: u64,
    },
    /// Precheck refused the exported NDJSON stream before external checker launch.
    ReplayPrecheckFailed(PrecheckErr),
    /// Supervised external kernel checker refused or crashed (`WIFEXITED`-first).
    ReplaySupervisorRejected(SuperviseReject),
    /// Native execution exit status did not match `#![run(N)]`, trap expectation, or `K_unsound`.
    NativeRunMismatch {
        /// Observed supervised process verdict.
        observed: ProcVerdict,
        /// Expected exit status (`Option::Some(N)`) or hardware trap (`Option::None`).
        expected_exit: Option<u8>,
    },
    /// Underlying OS process error while invoking `tlc` or the compiled test binary.
    ProcFailed(ProcError),
}

impl Drop for TestFailureReason {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TestFailureReason::OracleStageMismatch { stage: _, detail } => {
                let _ = detail;
            }
            TestFailureReason::CheckErrCodeMismatch { expected_code, observed_codes } => {
                let _ = (expected_code, observed_codes);
            }
            TestFailureReason::AnchorNotMatched { expected_anchor } => {
                let _ = expected_anchor;
            }
            TestFailureReason::UnprovedTopLevelLaw { law_path, status: _ } => {
                let _ = law_path;
            }
            TestFailureReason::ProcFailed(e) => {
                let _ = e;
            }
            TestFailureReason::HeaderInvalid(_)
            | TestFailureReason::MissingMainReturnsRunLaw
            | TestFailureReason::UncountedMainLawWaiver
            | TestFailureReason::StepBudgetExceeded { .. }
            | TestFailureReason::ReplayPrecheckFailed(_)
            | TestFailureReason::ReplaySupervisorRejected(_)
            | TestFailureReason::NativeRunMismatch { .. } => {}
        }
    }
}

/// Configuration for one invocation of the 5-stage test runner.
///
/// Notice that `--skip-replay` and `--allow-any-axioms` are structurally ABSENT from this config:
/// Stage 4 supervised strict-two-axiom kernel replay is unconditional on every trust run.
pub struct TestRunnerConfig {
    /// Path to the `tlc` compiler binary under test.
    pub tlc_binary_path: String,
    /// Root `tests/` directory containing `L0_prim..L6_apps`, `K_unsound`, `certs`, `zero_cost`, `store`, `checker_corpus`.
    pub tests_root: String,
    /// Pinned external checker (`lean-gen`, `tl-replay`, or `nanoda_bin`) for Stage 4 replay.
    pub checker_pin: CheckerPin,
    /// Pinned Lean 4.35 `Init` base spec verified by `precheck_closed_stream` before launch.
    pub pinned_base: PinnedBaseSpec,
    /// Hard `RLIMIT_AS` / `RLIMIT_STACK` / wall timeout bounds for Stage 4 external checkers.
    pub checker_limits: ResourceLimits,
    /// Active gate tier (must be `GateKind::PerCommit`, `Nightly`, or `Release`; never `EditLoop`).
    pub gate: GateKind,
    /// Optional substring filter selecting a subset of test paths (`Option::None` = full suite).
    pub filter_prefix: Option<String>,
    /// Hard per-test native execution timeout in seconds (`DEFAULT_SINGLE_TEST_TIMEOUT_SECS`).
    pub test_timeout_secs: u64,
}

impl Drop for TestRunnerConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TestRunnerConfig {
            tlc_binary_path,
            tests_root,
            checker_pin: _,
            pinned_base: _,
            checker_limits: _,
            gate: _,
            filter_prefix,
            test_timeout_secs: _,
        } = self;
        let _ = (tlc_binary_path, tests_root, filter_prefix);
    }
}

/// Detailed execution record for a single test file across Stages 1–5.
pub struct SingleTestReport {
    /// Stable read-only outcome projected into `TestOutcomeView`.
    pub outcome: TestCaseOutcome,
    /// Highest stage executed for this test.
    pub reached_stage: TestStage,
    /// Optional failure reason (`Option::None` iff the test passed all required checks).
    pub failure: Option<TestFailureReason>,
    /// Checker status that vouched for Stage 4 (`Option::None` for Stage 1–3 negative oracles).
    pub checker_status: Option<LeafCheckerStatus>,
}

impl Drop for SingleTestReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SingleTestReport { outcome, reached_stage: _, failure, checker_status: _ } = self;
        let _ = (outcome, failure);
    }
}

impl SingleTestReport {
    /// Returns `true` iff this test passed its 5-stage oracle, step budget, and `main_returns_run`.
    pub open(pub) fn passed(&self) -> (ok: bool)
        ensures ok <==> self.failure.is_none()
    {
        self.failure.is_none()
    }
}

/// Complete suite report returned by `run_test_suite`, combining per-test outcomes, ratchets, and
/// the stable `tools::query::tests::TestOutcomeView`.
pub struct TestSuiteReport {
    /// Individual test reports in deterministic path order.
    pub reports: Vec<SingleTestReport>,
    /// Ratchet check for `known_unsound_cases` (`tests/K_unsound`) against `tests/budgets.toml`.
    pub unsound_ratchet: RatchetVerdict,
    /// Ratchet check for `main_law_waivers` (capped at `0` in Tactile).
    pub main_waiver_ratchet: RatchetVerdict,
    /// Measured `tests/K_unsound` count.
    pub observed_unsound_cases: u64,
    /// Measured `main_law_waivers` count (must be `0` under Tactile policy).
    pub observed_main_waivers: u64,
    /// Number of test cases that passed.
    pub passed_cases: usize,
    /// Number of test cases that failed.
    pub failed_cases: usize,
    /// Stable read-only `TestOutcomeView` ready for `tools::query::Queries`.
    pub outcome_view: TestOutcomeView,
}

impl Drop for TestSuiteReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TestSuiteReport {
            reports,
            unsound_ratchet: _,
            main_waiver_ratchet: _,
            observed_unsound_cases: _,
            observed_main_waivers: _,
            passed_cases: _,
            failed_cases: _,
            outcome_view,
        } = self;
        let _ = (reports, outcome_view);
    }
}

impl TestSuiteReport {
    /// True iff zero tests failed AND both `[ratchets]` (`known_unsound_cases`, `main_law_waivers`) passed.
    pub open(pub) fn suite_passed(&self) -> (ok: bool)
        ensures ok <==> (self.failed_cases == 0usize
            && self.unsound_ratchet.passed()
            && self.main_waiver_ratchet.passed())
    {
        self.failed_cases == 0usize
            && self.unsound_ratchet.passed()
            && self.main_waiver_ratchet.passed()
    }
}

// ---- Pure Decision Helpers & Ghost Specifications ---------------------------------------------------

/// Checks whether a supervised `ProcVerdict` indicates a synchronous hardware trap stop (`run_trap`).
pub open(pub) fn verdict_is_hardware_trap(v: ProcVerdict) -> (is_trap: bool)
    ensures match v {
        ProcVerdict::ExitedZero | ProcVerdict::NonZeroExit(_) | ProcVerdict::TimedOut => !is_trap,
        _ => true,
    }
{
    match v {
        ProcVerdict::KilledBySignal { sig, .. } => {
            sig == SIG_TRAP || sig == SIG_ILL || sig == 6u8 || sig == 8u8
        }
        ProcVerdict::Stopped(sig) => sig == SIG_TRAP || sig == SIG_ILL,
        ProcVerdict::ExitedZero | ProcVerdict::NonZeroExit(_) | ProcVerdict::TimedOut => false,
    }
}

/// Checks whether a supervised `ProcVerdict` matches an expected normal exit status `expected_exit`
/// (`WIFEXITED`-first: signals and timeouts NEVER match any exit code).
pub open(pub) fn verdict_matches_exit(v: ProcVerdict, expected_exit: u8) -> (ok: bool)
    ensures (expected_exit == 0u8) ==> (ok <==> (v == ProcVerdict::ExitedZero))
    ensures (expected_exit != 0u8) ==> (ok <==> (v == ProcVerdict::NonZeroExit(expected_exit)))
{
    if expected_exit == 0u8 {
        match v {
            ProcVerdict::ExitedZero => true,
            _ => false,
        }
    } else {
        match v {
            ProcVerdict::NonZeroExit(c) => c == expected_exit,
            _ => false,
        }
    }
}

/// Validates that a `TestFileHeader`'s `main_returns_run` requirement holds with zero waivers
/// (every `pass` test defining `fn main` MUST prove `main() == N`).
pub open(pub) fn check_main_law_zero_waivers(header: &TestFileHeader) -> (st: MainLawStatus)
    ensures header.has_uncounted_waiver ==> (st == MainLawStatus::Missing)
    ensures (!header.defines_main && !header.has_uncounted_waiver)
        ==> (st == MainLawStatus::NotApplicable)
    ensures (header.defines_main && header.has_main_returns_run_law && !header.has_uncounted_waiver)
        ==> (st == MainLawStatus::Proved)
{
    if header.has_uncounted_waiver {
        MainLawStatus::Missing
    } else if !header.defines_main {
        MainLawStatus::NotApplicable
    } else if header.has_main_returns_run_law {
        MainLawStatus::Proved
    } else {
        MainLawStatus::Missing
    }
}

/// Ghost predicate: `TestRunnerConfig` enforces a real counted gate (never `EditLoop` resident mode)
/// and a positive per-test timeout.
pub open(pub) ghost fn runner_config_is_strict_spec(cfg: &TestRunnerConfig) -> Prop {
    cfg.gate != GateKind::EditLoop
        && cfg.test_timeout_secs > 0u64
        && cfg.checker_pin.counts_for_gates
        && receipt_satisfies_gate(CheckMode::FreshProcess, GateKind::PerCommit)
}

/// Ghost predicate: every passing `TestCaseOutcome` in `cases` that defines `fn main` has
/// `MainLawStatus::Proved` (zero waivers).
pub open(pub) ghost fn zero_main_law_waivers_spec(cases: Seq<TestCaseOutcome>) -> Prop {
    main_law_waiver_count_spec(cases) == 0
}

// ---- Private Helpers for Header Parsing, TOML Loading, Discovery & Stage Execution ------------------

fn bytes_have_no_hash_ordinal(bytes: &[u8]) -> (ok: bool)
    ensures ok <==> has_no_hash_ordinal(bytes.view())
{
    let mut i: usize = 0usize;
    while i + 1usize < bytes.len()
        invariant forall k: Nat {
            (k < (i as Nat) && k + 1 < bytes.view().len() && bytes.view().index_at(k) == b'#')
                ==> !(b'0' <= bytes.view().index_at(k + 1) && bytes.view().index_at(k + 1) <= b'9')
        }
        decreases bytes.len() - i
    {
        if bytes[i] == b'#' && b'0' <= bytes[i + 1usize] && bytes[i + 1usize] <= b'9' {
            return false;
        }
        i += 1usize;
    }
    true
}

fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < a.len()
        invariant i <= a.len()
        decreases a.len() - i
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1usize;
    }
    true
}

fn bytes_starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
    if prefix.len() > haystack.len() {
        return false;
    }
    bytes_eq(&haystack[0usize..prefix.len()], prefix)
}

fn bytes_ends_with(haystack: &[u8], suffix: &[u8]) -> bool {
    if suffix.len() > haystack.len() {
        return false;
    }
    bytes_eq(&haystack[haystack.len() - suffix.len()..haystack.len()], suffix)
}

fn bytes_contains(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.len() == 0usize {
        return true;
    }
    if needle.len() > haystack.len() {
        return false;
    }
    let limit = haystack.len() - needle.len();
    let mut start: usize = 0usize;
    while start <= limit
        invariant start <= limit + 1usize
        decreases (limit + 1usize) - start
    {
        if bytes_eq(&haystack[start..start + needle.len()], needle) {
            return true;
        }
        start += 1usize;
    }
    false
}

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

fn trim_ascii_slice(bs: &[u8]) -> (r: &[u8])
    ensures r.len() <= bs.len()
{
    let mut lo: usize = 0usize;
    let mut hi: usize = bs.len();
    while lo < hi
        invariant lo <= hi && hi <= bs.len()
        decreases hi - lo
    {
        let c = bs[lo];
        if c == b' ' || c == b'\t' || c == b'\r' || c == b'\n' {
            lo += 1usize;
        } else {
            break;
        }
    }
    while hi > lo
        invariant lo <= hi && hi <= bs.len()
        decreases hi - lo
    {
        let c = bs[hi - 1usize];
        if c == b' ' || c == b'\t' || c == b'\r' || c == b'\n' {
            hi -= 1usize;
        } else {
            break;
        }
    }
    &bs[lo..hi]
}

fn bytes_to_string_lossy(bs: &[u8]) -> (s: String) with Alloc
    ensures s.len() <= bs.len()
{
    let mut buf: Vec<u8> = Vec::with_capacity(bs.len());
    let mut i: usize = 0usize;
    while i < bs.len()
        invariant i <= bs.len() && buf.len() == i
        decreases bs.len() - i
    {
        buf.push(bs[i]);
        i += 1usize;
    }
    match String::from_utf8(buf) {
        Result::Ok(st) => st,
        Result::Err(_) => String::new(),
    }
}

fn parse_u64_decimal(bs: &[u8]) -> Option<u64> {
    let trimmed = trim_ascii_slice(bs);
    if trimmed.len() == 0usize {
        return Option::None;
    }
    let mut acc: u64 = 0u64;
    let mut digits: usize = 0usize;
    let mut i: usize = 0usize;
    while i < trimmed.len()
        invariant i <= trimmed.len()
        decreases trimmed.len() - i
    {
        let c = trimmed[i];
        if c == b'_' {
            i += 1usize;
            continue;
        }
        if c < b'0' || c > b'9' {
            return Option::None;
        }
        let d: u64 = (c - b'0') as u64;
        if acc > (0xffff_ffff_ffff_ffffu64 - d) / 10u64 {
            return Option::None;
        }
        acc = (acc * 10u64) + d;
        digits += 1usize;
        i += 1usize;
    }
    if digits == 0usize {
        Option::None
    } else {
        Option::Some(acc)
    }
}

fn strip_double_quotes(bs: &[u8]) -> Option<&[u8]> {
    let t = trim_ascii_slice(bs);
    if t.len() >= 2usize && t[0usize] == b'"' && t[t.len() - 1usize] == b'"' {
        Option::Some(&t[1usize..t.len() - 1usize])
    } else {
        Option::None
    }
}

fn strip_toml_comment(line: &[u8]) -> &[u8] {
    let mut in_quotes: bool = false;
    let mut escaped: bool = false;
    let mut i: usize = 0usize;
    while i < line.len()
        invariant i <= line.len()
        decreases line.len() - i
    {
        let c = line[i];
        if in_quotes {
            if escaped {
                escaped = false;
            } else if c == b'\\' {
                escaped = true;
            } else if c == b'"' {
                in_quotes = false;
            }
        } else if c == b'"' {
            in_quotes = true;
        } else if c == b'#' {
            return &line[0usize..i];
        }
        i += 1usize;
    }
    line
}

fn infer_tier_from_path(path: &str) -> Option<TestSuiteTier> {
    let bs = path.as_bytes();
    if bytes_contains(bs, b"L0_prim/") {
        Option::Some(TestSuiteTier::L0Prim)
    } else if bytes_contains(bs, b"L1_data/") {
        Option::Some(TestSuiteTier::L1Data)
    } else if bytes_contains(bs, b"L2_poly/") {
        Option::Some(TestSuiteTier::L2Poly)
    } else if bytes_contains(bs, b"L3_proof/") {
        Option::Some(TestSuiteTier::L3Proof)
    } else if bytes_contains(bs, b"L4_eff/") {
        Option::Some(TestSuiteTier::L4Eff)
    } else if bytes_contains(bs, b"L5_reify/") {
        Option::Some(TestSuiteTier::L5Reify)
    } else if bytes_contains(bs, b"L6_apps/") {
        Option::Some(TestSuiteTier::L6Apps)
    } else if bytes_contains(bs, b"K_unsound/") {
        Option::Some(TestSuiteTier::KUnsound)
    } else if bytes_contains(bs, b"certs/") {
        Option::Some(TestSuiteTier::CertsMustRefuse)
    } else if bytes_contains(bs, b"zero_cost/") {
        Option::Some(TestSuiteTier::ZeroCost)
    } else if bytes_contains(bs, b"store/") {
        Option::Some(TestSuiteTier::Store)
    } else if bytes_contains(bs, b"checker_corpus/") {
        Option::Some(TestSuiteTier::CheckerCorpus)
    } else {
        Option::None
    }
}

fn is_tier_section_name(sec: &[u8]) -> bool {
    bytes_eq(sec, b"L0_prim")
        || bytes_eq(sec, b"L1_data")
        || bytes_eq(sec, b"L2_poly")
        || bytes_eq(sec, b"L3_proof")
        || bytes_eq(sec, b"L4_eff")
        || bytes_eq(sec, b"L5_reify")
        || bytes_eq(sec, b"L6_apps")
        || bytes_eq(sec, b"K_unsound")
        || bytes_eq(sec, b"certs")
        || bytes_eq(sec, b"zero_cost")
        || bytes_eq(sec, b"store")
        || bytes_eq(sec, b"checker_corpus")
}

fn parse_oracle_inner(inner: &[u8]) -> (res: Result<ParsedOracleAttr, HeaderParseErr>) with Alloc
    ensures match &res {
        Result::Ok(a) => a.anchor_is_valid_spec(),
        Result::Err(_) => true,
    }
{
    let t = trim_ascii_slice(inner);
    if bytes_eq(t, b"pass") {
        Result::Ok(ParsedOracleAttr::Pass)
    } else if bytes_eq(t, b"parse_err") {
        Result::Ok(ParsedOracleAttr::ParseErr)
    } else if bytes_eq(t, b"run_trap") {
        Result::Ok(ParsedOracleAttr::RunTrap)
    } else if bytes_eq(t, b"faithful") {
        Result::Ok(ParsedOracleAttr::Faithful)
    } else if bytes_eq(t, b"rejected") {
        Result::Ok(ParsedOracleAttr::Rejected)
    } else if bytes_eq(t, b"unsound_accepted") {
        Result::Ok(ParsedOracleAttr::UnsoundAccepted)
    } else if t.len() >= 11usize && bytes_starts_with(t, b"check_err(") && bytes_ends_with(t, b")") {
        let arg = &t[10usize..t.len() - 1usize];
        match strip_double_quotes(arg) {
            Option::Some(raw_code) => {
                let code = bytes_to_string_lossy(raw_code);
                if code.len() == 0usize {
                    Result::Err(HeaderParseErr::MalformedOracleAttr)
                } else {
                    Result::Ok(ParsedOracleAttr::CheckErr { code })
                }
            }
            Option::None => Result::Err(HeaderParseErr::MalformedOracleAttr),
        }
    } else if t.len() >= 9usize && bytes_starts_with(t, b"refuted(") && bytes_ends_with(t, b")") {
        let arg = &t[8usize..t.len() - 1usize];
        match strip_double_quotes(arg) {
            Option::Some(raw_anchor) => {
                let anchor = bytes_to_string_lossy(raw_anchor);
                if anchor.len() == 0usize {
                    Result::Err(HeaderParseErr::MalformedOracleAttr)
                } else if !bytes_have_no_hash_ordinal(anchor.as_bytes()) {
                    Result::Err(HeaderParseErr::HashOrdinalForbiddenInAnchor)
                } else {
                    Result::Ok(ParsedOracleAttr::Refuted { anchor })
                }
            }
            Option::None => Result::Err(HeaderParseErr::MalformedOracleAttr),
        }
    } else if t.len() >= 10usize && bytes_starts_with(t, b"unproved(") && bytes_ends_with(t, b")") {
        let arg = &t[9usize..t.len() - 1usize];
        match strip_double_quotes(arg) {
            Option::Some(raw_anchor) => {
                let anchor = bytes_to_string_lossy(raw_anchor);
                if anchor.len() == 0usize {
                    Result::Err(HeaderParseErr::MalformedOracleAttr)
                } else if !bytes_have_no_hash_ordinal(anchor.as_bytes()) {
                    Result::Err(HeaderParseErr::HashOrdinalForbiddenInAnchor)
                } else {
                    Result::Ok(ParsedOracleAttr::Unproved { anchor })
                }
            }
            Option::None => Result::Err(HeaderParseErr::MalformedOracleAttr),
        }
    } else {
        Result::Err(HeaderParseErr::MalformedOracleAttr)
    }
}

fn parse_observed_steps_from_output(stdout: &[u8], stderr: &[u8]) -> u64 {
    let needle = b"steps=";
    let mut scan_idx: usize = 0usize;
    while scan_idx < 2usize
        invariant scan_idx <= 2usize
        decreases 2usize - scan_idx
    {
        let buf = if scan_idx == 0usize { stdout } else { stderr };
        if buf.len() >= needle.len() {
            let limit = buf.len() - needle.len();
            let mut i: usize = 0usize;
            while i <= limit
                invariant i <= limit + 1usize
                decreases (limit + 1usize) - i
            {
                if bytes_eq(&buf[i..i + needle.len()], needle) {
                    let start = i + needle.len();
                    let mut end = start;
                    while end < buf.len() && b'0' <= buf[end] && buf[end] <= b'9'
                        invariant start <= end && end <= buf.len()
                        decreases buf.len() - end
                    {
                        end += 1usize;
                    }
                    if end > start {
                        if let Option::Some(val) = parse_u64_decimal(&buf[start..end]) {
                            return val;
                        }
                    }
                }
                i += 1usize;
            }
        }
        scan_idx += 1usize;
    }
    0u64
}

fn count_ndjson_decls(stream: &[u8]) -> u64 {
    let mut count: u64 = 0u64;
    let mut start: usize = 0usize;
    while start < stream.len()
        invariant start <= stream.len()
        decreases stream.len() - start
    {
        let mut end = start;
        while end < stream.len() && stream[end] != b'\n'
            invariant start <= end && end <= stream.len()
            decreases stream.len() - end
        {
            end += 1usize;
        }
        let line = trim_ascii_slice(&stream[start..end]);
        if line.len() > 0usize
            && (bytes_contains(line, b"\"def\"")
                || bytes_contains(line, b"\"thm\"")
                || bytes_contains(line, b"\"axiom\"")
                || bytes_contains(line, b"\"opaque\"")
                || bytes_contains(line, b"\"quot\"")
                || bytes_contains(line, b"\"inductive\""))
        {
            count = count.saturating_add(1u64);
        }
        start = if end < stream.len() { end + 1usize } else { stream.len() };
    }
    count
}

fn clone_main_law_status(st: &MainLawStatus) -> (out: MainLawStatus) with Alloc
    ensures out.is_waived() == st.is_waived()
{
    match st {
        MainLawStatus::NotApplicable => MainLawStatus::NotApplicable,
        MainLawStatus::Proved => MainLawStatus::Proved,
        MainLawStatus::Waived { reason } => MainLawStatus::Waived { reason: reason.clone() },
        MainLawStatus::Missing => MainLawStatus::Missing,
    }
}

fn clone_test_case_outcome(c: &TestCaseOutcome) -> (out: TestCaseOutcome) with Alloc
    ensures out.tier == c.tier
        && out.expected == c.expected
        && out.main_law.is_waived() == c.main_law.is_waived()
{
    TestCaseOutcome {
        test_path: c.test_path.clone(),
        tier: c.tier,
        expected: c.expected,
        oracle_matched: c.oracle_matched,
        all_laws_proved: c.all_laws_proved,
        main_law: clone_main_law_status(&c.main_law),
        step_budget: c.step_budget.copy(),
        receipt_key: c.receipt_key.copy(),
    }
}

fn fail_single_report(
    test_path: &str,
    tier: TestSuiteTier,
    expected: OracleExpectation,
    main_law: MainLawStatus,
    step_budget: Option<StepBudgetCheck>,
    reached_stage: TestStage,
    reason: TestFailureReason,
) -> (rep: SingleTestReport) with Alloc
    ensures !rep.passed()
{
    SingleTestReport {
        outcome: TestCaseOutcome {
            test_path: String::from_str(test_path),
            tier,
            expected,
            oracle_matched: false,
            all_laws_proved: false,
            main_law,
            step_budget,
            receipt_key: Option::None,
        },
        reached_stage,
        failure: Option::Some(reason),
        checker_status: Option::None,
    }
}

fn contains_string(xs: &[String], target: &str) -> bool {
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len()
        decreases xs.len() - i
    {
        if xs[i].as_str() == target {
            return true;
        }
        i += 1usize;
    }
    false
}

// ---- Test Runner Entry Points -----------------------------------------------------------------------

/// Parses `#![oracle(..)]` and `#![run(N)]` inner attributes from a test file's source text,
/// refusing missing/duplicate oracles, `#k` positional ordinals in anchors, and tier mismatches.
pub fn parse_test_header(
    test_path: &str,
    tier: TestSuiteTier,
    source_text: &str,
) -> (res: Result<TestFileHeader, HeaderParseErr>) with Alloc
    requires !test_path.is_empty()
    ensures match &res {
        Result::Ok(h) => h.oracle.anchor_is_valid_spec()
            && ((tier == TestSuiteTier::KUnsound)
                <==> match h.oracle {
                    ParsedOracleAttr::UnsoundAccepted => true,
                    _ => false,
                }),
        Result::Err(_) => true,
    }
{
    let bs = source_text.as_bytes();
    let mut oracle_opt: Option<ParsedOracleAttr> = Option::None;
    let mut expected_run_exit: u8 = 0u8;
    let mut defines_main: bool = false;
    let mut has_main_returns_run_law: bool = false;
    let mut has_uncounted_waiver: bool = false;
    let mut start: usize = 0usize;
    while start < bs.len()
        invariant start <= bs.len()
        invariant match &oracle_opt {
            Option::Some(a) => a.anchor_is_valid_spec(),
            Option::None => true,
        }
        decreases bs.len() - start
    {
        let mut end = start;
        while end < bs.len() && bs[end] != b'\n'
            invariant start <= end && end <= bs.len()
            decreases bs.len() - end
        {
            end += 1usize;
        }
        let line = trim_ascii_slice(&bs[start..end]);
        if line.len() >= 12usize && bytes_starts_with(line, b"#![oracle(") && bytes_ends_with(line, b")]") {
            if oracle_opt.is_some() {
                return Result::Err(HeaderParseErr::DuplicateOracleAttr);
            }
            let inner = &line[10usize..line.len() - 2usize];
            let parsed = match parse_oracle_inner(inner) {
                Result::Ok(a) => a,
                Result::Err(e) => return Result::Err(e),
            };
            oracle_opt = Option::Some(parsed);
        } else if line.len() >= 9usize && bytes_starts_with(line, b"#![run(") && bytes_ends_with(line, b")]") {
            let inner = &line[7usize..line.len() - 2usize];
            match parse_u64_decimal(inner) {
                Option::Some(val) => {
                    if val > 255u64 {
                        return Result::Err(HeaderParseErr::MalformedRunAttr);
                    }
                    expected_run_exit = u8::narrow(val);
                }
                Option::None => return Result::Err(HeaderParseErr::MalformedRunAttr),
            }
        } else if bytes_contains(line, b"MAIN_LAW:") || bytes_starts_with(line, b"#![main_law(") {
            has_uncounted_waiver = true;
        } else if !bytes_starts_with(line, b"//") {
            if bytes_starts_with(line, b"pub fn main(")
                || bytes_starts_with(line, b"fn main(")
                || bytes_contains(line, b" fn main(")
            {
                defines_main = true;
            }
            if bytes_contains(line, b"law main_returns_run") {
                has_main_returns_run_law = true;
            }
        }
        start = if end < bs.len() { end + 1usize } else { bs.len() };
    }
    let oracle = match oracle_opt {
        Option::Some(a) => a,
        Option::None => return Result::Err(HeaderParseErr::MissingOracleAttr),
    };
    let is_unsound_oracle = match &oracle {
        ParsedOracleAttr::UnsoundAccepted => true,
        _ => false,
    };
    if (tier == TestSuiteTier::KUnsound) != is_unsound_oracle {
        return Result::Err(HeaderParseErr::UnsoundOracleTierMismatch);
    }
    Result::Ok(TestFileHeader {
        test_path: String::from_str(test_path),
        tier,
        oracle,
        expected_run_exit,
        defines_main,
        has_main_returns_run_law,
        has_uncounted_waiver,
    })
}

/// Parses `tests/budgets.toml` into a `BudgetsManifest` containing per-test deterministic step
/// ceilings and `[ratchets]` caps (`known_unsound_cases`, `main_law_waivers`).
pub fn load_budgets_manifest(path: &str) -> (res: Result<BudgetsManifest, OsError>)
    with World + Alloc + div
    requires !path.is_empty()
    ensures match &res {
        Result::Ok(m) => m.main_law_waivers_cap == MAIN_LAW_WAIVERS_CAP,
        Result::Err(_) => true,
    }
{
    let text = read_to_string(path)?;
    let bs = text.as_bytes();
    let mut per_test_step_budgets: HashMap<String, u64> = HashMap::new();
    let mut tier_budgets: HashMap<String, TierBudgetSpec> = HashMap::new();
    let mut default_step_budget: u64 = DEFAULT_TEST_STEP_BUDGET;
    let mut median_law_steps: u64 = DEFAULT_TEST_STEP_BUDGET;
    let mut max_law_steps: u64 = 2_000_000u64;
    let mut max_file_steps: u64 = 10_000_000u64;
    let mut single_test_timeout_secs: u64 = DEFAULT_SINGLE_TEST_TIMEOUT_SECS;
    let mut advisory_median_law_us: u64 = 250u64;
    let mut known_unsound_cap: u64 = 0u64;
    let mut dropped_passes_cap: u64 = 0u64;
    let mut std_known_codegen_errors_cap: u64 = 0u64;
    let mut unproved_laws_cap: u64 = 0u64;
    let mut cal_machine_id = String::new();
    let mut cal_arch: TargetArchKind = TargetArchKind::Aarch64Macos;
    let mut cal_steps_per_us: u64 = 0u64;
    let mut cal_insns_per_step: u64 = 0u64;
    let mut cal_iters: u64 = 0u64;
    let mut cal_measured_ns: u64 = 0u64;
    let mut has_calibration: bool = false;
    let mut current_section = String::new();

    let mut start: usize = 0usize;
    while start < bs.len()
        invariant start <= bs.len()
        decreases bs.len() - start
    {
        let mut end = start;
        while end < bs.len() && bs[end] != b'\n'
            invariant start <= end && end <= bs.len()
            decreases bs.len() - end
        {
            end += 1usize;
        }
        let cleaned = trim_ascii_slice(strip_toml_comment(&bs[start..end]));
        if cleaned.len() >= 2usize && cleaned[0usize] == b'[' && cleaned[cleaned.len() - 1usize] == b']' {
            let sec = trim_ascii_slice(&cleaned[1usize..cleaned.len() - 1usize]);
            current_section = bytes_to_string_lossy(sec);
            if bytes_eq(sec, b"calibration") {
                has_calibration = true;
            }
        } else if cleaned.len() > 0usize {
            let mut eq_pos: Option<usize> = Option::None;
            let mut in_q: bool = false;
            let mut p: usize = 0usize;
            while p < cleaned.len()
                invariant p <= cleaned.len()
                decreases cleaned.len() - p
            {
                if cleaned[p] == b'"' {
                    in_q = !in_q;
                } else if !in_q && cleaned[p] == b'=' {
                    eq_pos = Option::Some(p);
                    break;
                }
                p += 1usize;
            }
            if let Option::Some(ep) = eq_pos {
                let raw_key = trim_ascii_slice(&cleaned[0usize..ep]);
                let raw_val = trim_ascii_slice(&cleaned[ep + 1usize..cleaned.len()]);
                let sec_bs = current_section.as_bytes();
                if sec_bs.len() == 0usize {
                    if let Option::Some(v) = parse_u64_decimal(raw_val) {
                        if bytes_eq(raw_key, b"default_step_budget") {
                            default_step_budget = v;
                        } else if bytes_eq(raw_key, b"median_law_steps") {
                            median_law_steps = v;
                        } else if bytes_eq(raw_key, b"max_law_steps") {
                            max_law_steps = v;
                        } else if bytes_eq(raw_key, b"max_file_steps") {
                            max_file_steps = v;
                        } else if bytes_eq(raw_key, b"single_test_timeout_secs") {
                            single_test_timeout_secs = v;
                        } else if bytes_eq(raw_key, b"advisory_median_law_us") {
                            advisory_median_law_us = v;
                        }
                    }
                } else if bytes_eq(sec_bs, b"calibration") {
                    if bytes_eq(raw_key, b"machine_id") {
                        if let Option::Some(q) = strip_double_quotes(raw_val) {
                            cal_machine_id = bytes_to_string_lossy(q);
                        }
                    } else if bytes_eq(raw_key, b"target_arch") {
                        if let Option::Some(q) = strip_double_quotes(raw_val) {
                            let arch_s = bytes_to_string_lossy(q);
                            if let Option::Some(k) = TargetArchKind::parse(arch_s.as_str()) {
                                cal_arch = k;
                            }
                        }
                    } else if let Option::Some(v) = parse_u64_decimal(raw_val) {
                        if bytes_eq(raw_key, b"steps_per_us_x1000") {
                            cal_steps_per_us = v;
                        } else if bytes_eq(raw_key, b"insns_per_step_x1000") {
                            cal_insns_per_step = v;
                        } else if bytes_eq(raw_key, b"calibration_iters") {
                            cal_iters = v;
                        } else if bytes_eq(raw_key, b"measured_ns") {
                            cal_measured_ns = v;
                        }
                    }
                } else if bytes_eq(sec_bs, b"per_test_step_budgets") {
                    if let Option::Some(v) = parse_u64_decimal(raw_val) {
                        let key_slice = match strip_double_quotes(raw_key) {
                            Option::Some(unq) => unq,
                            Option::None => raw_key,
                        };
                        let key_str = bytes_to_string_lossy(key_slice);
                        let _ = per_test_step_budgets.insert(key_str, v);
                    }
                } else if bytes_eq(sec_bs, b"ratchets") {
                    if let Option::Some(v) = parse_u64_decimal(raw_val) {
                        if bytes_eq(raw_key, b"known_unsound_cases") {
                            known_unsound_cap = v;
                        } else if bytes_eq(raw_key, b"main_law_waivers") {
                            if v != MAIN_LAW_WAIVERS_CAP {
                                return Result::Err(OsError::from_errno(EINVAL));
                            }
                        } else if bytes_eq(raw_key, b"dropped_passes") {
                            dropped_passes_cap = v;
                        } else if bytes_eq(raw_key, b"std_known_codegen_errors") {
                            std_known_codegen_errors_cap = v;
                        } else if bytes_eq(raw_key, b"unproved_laws") {
                            unproved_laws_cap = v;
                        }
                    }
                } else if is_tier_section_name(sec_bs) {
                    if let Option::Some(v) = parse_u64_decimal(raw_val) {
                        let tier_key = current_section.clone();
                        let cur = match tier_budgets.get(&tier_key) {
                            Option::Some(prev) => TierBudgetSpec {
                                median_law_steps: prev.median_law_steps,
                                max_law_steps: prev.max_law_steps,
                                max_file_steps: prev.max_file_steps,
                            },
                            Option::None => TierBudgetSpec {
                                median_law_steps,
                                max_law_steps,
                                max_file_steps,
                            },
                        };
                        let updated = if bytes_eq(raw_key, b"median_law_steps") {
                            TierBudgetSpec {
                                median_law_steps: v,
                                max_law_steps: cur.max_law_steps,
                                max_file_steps: cur.max_file_steps,
                            }
                        } else if bytes_eq(raw_key, b"max_law_steps") {
                            TierBudgetSpec {
                                median_law_steps: cur.median_law_steps,
                                max_law_steps: v,
                                max_file_steps: cur.max_file_steps,
                            }
                        } else if bytes_eq(raw_key, b"max_file_steps") {
                            TierBudgetSpec {
                                median_law_steps: cur.median_law_steps,
                                max_law_steps: cur.max_law_steps,
                                max_file_steps: v,
                            }
                        } else {
                            cur
                        };
                        let _ = tier_budgets.insert(tier_key, updated);
                    }
                }
            }
        }
        start = if end < bs.len() { end + 1usize } else { bs.len() };
    }
    let calibration = if has_calibration && cal_steps_per_us > 0u64 && cal_insns_per_step > 0u64 {
        Option::Some(MachineCalibration {
            machine_id: cal_machine_id,
            target_arch: cal_arch,
            steps_per_us_x1000: cal_steps_per_us,
            insns_per_step_x1000: cal_insns_per_step,
            calibration_iters: cal_iters,
            measured_ns: cal_measured_ns,
        })
    } else {
        Option::None
    };
    Result::Ok(BudgetsManifest {
        per_test_step_budgets,
        tier_budgets,
        default_step_budget,
        median_law_steps,
        max_law_steps,
        max_file_steps,
        single_test_timeout_secs,
        advisory_median_law_us,
        known_unsound_cap,
        main_law_waivers_cap: MAIN_LAW_WAIVERS_CAP,
        dropped_passes_cap,
        std_known_codegen_errors_cap,
        unproved_laws_cap,
        calibration,
    })
}

/// Checks Stage 4 supervised external kernel replay on an exported closed NDJSON stream:
/// runs `precheck_closed_stream` BEFORE launch and `supervise_checker` AROUND the external binary,
/// enforcing strict `{propext, Quot.sound}` structured-name axiom policy and full declaration count.
pub fn replay_test_stream_supervised(
    ndjson_stream: &[u8],
    cfg: &TestRunnerConfig,
) -> (res: Result<SupervisedAccept, TestFailureReason>) with SupervisorOs + PrecheckHeap + Alloc + div
    requires runner_config_is_strict_spec(cfg)
    ensures true
{
    let pre = match precheck_closed_stream(ndjson_stream, &cfg.pinned_base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(TestFailureReason::ReplayPrecheckFailed(e)),
    };
    let args: &[&[u8]] = match &cfg.checker_pin.kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => {
            &[b"--stdin", b"--stats", b"--strict-axioms"]
        }
        CheckerKind::TlReplay => &[b"replay", b"-"],
        CheckerKind::Nanoda => &[b"--hard", b"-"],
    };
    match supervise_checker(&cfg.checker_pin, args, &cfg.checker_limits, pre.total_declarations, true) {
        Result::Ok(acc) => Result::Ok(acc),
        Result::Err(rej) => Result::Err(TestFailureReason::ReplaySupervisorRejected(rej)),
    }
}

/// Executes all applicable stages (1..5) for a single test file:
/// - passes `--proof-store ""` during Stage 3 so `TL_PROOF_STORE` never skews cold step counts;
/// - gates Stage 3 strictly on `StepBudgetCheck::within_budget()` (deterministic steps, never wall clock);
/// - enforces `main_returns_run` with zero waivers on every `pass` test defining `fn main`;
/// - verifies every top-level `law` is a kernel-accepted theorem;
/// - runs Stage 4 strict supervised kernel replay and Stage 5 native execution via `run_supervised`.
pub fn run_single_test(
    cfg: &TestRunnerConfig,
    budgets: &BudgetsManifest,
    test_path: &str,
    tier: TestSuiteTier,
) -> (rep: SingleTestReport) with SupervisorOs + World + Alloc + Steps + Trace + div
    requires !test_path.is_empty()
    requires runner_config_is_strict_spec(cfg)
    ensures rep.passed() ==> rep.outcome.oracle_matched
    ensures (rep.passed() && tier == TestSuiteTier::KUnsound)
        ==> match rep.outcome.expected {
            OracleExpectation::UnsoundAccepted { .. } => true,
            _ => false,
        }
{
    Steps::tick(1u64);
    let fallback_expected = if tier == TestSuiteTier::KUnsound {
        OracleExpectation::UnsoundAccepted { contradicting_exit: 0u8 }
    } else {
        OracleExpectation::Pass { expected_exit: 0u8 }
    };
    let src = match read_to_string(test_path) {
        Result::Ok(s) => s,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                fallback_expected,
                MainLawStatus::NotApplicable,
                Option::None,
                TestStage::Stage1Parse,
                TestFailureReason::HeaderInvalid(HeaderParseErr::IoFailed(e)),
            );
        }
    };
    let header = match parse_test_header(test_path, tier, src.as_str()) {
        Result::Ok(h) => h,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                fallback_expected,
                MainLawStatus::NotApplicable,
                Option::None,
                TestStage::Stage1Parse,
                TestFailureReason::HeaderInvalid(e),
            );
        }
    };
    let expected = header.oracle.to_expectation(header.expected_run_exit);
    let main_law_st = check_main_law_zero_waivers(&header);
    let timeout_dur = Duration::from_secs(cfg.test_timeout_secs);

    // Stage 1: `--parse`
    let mut parse_spec = ProcSpec::new(cfg.tlc_binary_path.as_str());
    parse_spec.policy.wall_timeout = timeout_dur;
    parse_spec.push_arg("--parse");
    parse_spec.push_arg(test_path);
    let parse_rep = match run_supervised(&parse_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::None,
                TestStage::Stage1Parse,
                TestFailureReason::ProcFailed(e),
            );
        }
    };
    match &header.oracle {
        ParsedOracleAttr::ParseErr => {
            if match parse_rep.verdict { ProcVerdict::NonZeroExit(_) => true, _ => false } {
                return SingleTestReport {
                    outcome: TestCaseOutcome {
                        test_path: String::from_str(test_path),
                        tier,
                        expected,
                        oracle_matched: true,
                        all_laws_proved: true,
                        main_law: MainLawStatus::NotApplicable,
                        step_budget: Option::None,
                        receipt_key: Option::None,
                    },
                    reached_stage: TestStage::Stage1Parse,
                    failure: Option::None,
                    checker_status: Option::None,
                };
            } else {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::None,
                    TestStage::Stage1Parse,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage1Parse,
                        detail: String::from_str("expected Stage 1 parse_err but `--parse` succeeded"),
                    },
                );
            }
        }
        _ => {
            if !parse_rep.verdict.is_clean_zero() {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    main_law_st,
                    Option::None,
                    TestStage::Stage1Parse,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage1Parse,
                        detail: String::from_str("unexpected Stage 1 `--parse` failure"),
                    },
                );
            }
        }
    }

    // Stage 2: `--check`
    let mut check_spec = ProcSpec::new(cfg.tlc_binary_path.as_str());
    check_spec.policy.wall_timeout = timeout_dur;
    check_spec.push_arg("--check");
    check_spec.push_arg(test_path);
    let check_rep = match run_supervised(&check_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::None,
                TestStage::Stage2Check,
                TestFailureReason::ProcFailed(e),
            );
        }
    };
    match &header.oracle {
        ParsedOracleAttr::CheckErr { code } => {
            if match check_rep.verdict { ProcVerdict::NonZeroExit(_) => true, _ => false } {
                let code_bs = code.as_bytes();
                if bytes_contains(check_rep.stderr.as_slice(), code_bs)
                    || bytes_contains(check_rep.stdout.as_slice(), code_bs)
                {
                    return SingleTestReport {
                        outcome: TestCaseOutcome {
                            test_path: String::from_str(test_path),
                            tier,
                            expected,
                            oracle_matched: true,
                            all_laws_proved: true,
                            main_law: MainLawStatus::NotApplicable,
                            step_budget: Option::None,
                            receipt_key: Option::None,
                        },
                        reached_stage: TestStage::Stage2Check,
                        failure: Option::None,
                        checker_status: Option::None,
                    };
                } else {
                    return fail_single_report(
                        test_path,
                        tier,
                        expected,
                        MainLawStatus::NotApplicable,
                        Option::None,
                        TestStage::Stage2Check,
                        TestFailureReason::CheckErrCodeMismatch {
                            expected_code: code.clone(),
                            observed_codes: Vec::new(),
                        },
                    );
                }
            } else {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::None,
                    TestStage::Stage2Check,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage2Check,
                        detail: String::from_str("expected Stage 2 check_err but `--check` succeeded"),
                    },
                );
            }
        }
        _ => {
            if !check_rep.verdict.is_clean_zero() {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    main_law_st,
                    Option::None,
                    TestStage::Stage2Check,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage2Check,
                        detail: String::from_str("unexpected Stage 2 `--check` failure"),
                    },
                );
            }
        }
    }

    // Enforce zero `main_law` waivers on `pass` tests defining `fn main`.
    if header.has_uncounted_waiver {
        return fail_single_report(
            test_path,
            tier,
            expected,
            MainLawStatus::Missing,
            Option::None,
            TestStage::Stage3Prove,
            TestFailureReason::UncountedMainLawWaiver,
        );
    }
    if match &header.oracle { ParsedOracleAttr::Pass => true, _ => false }
        && header.defines_main
        && !header.has_main_returns_run_law
    {
        return fail_single_report(
            test_path,
            tier,
            expected,
            MainLawStatus::Missing,
            Option::None,
            TestStage::Stage3Prove,
            TestFailureReason::MissingMainReturnsRunLaw,
        );
    }

    // Stage 3: cold `--prove` with `--proof-store ""` so `TL_PROOF_STORE` never skews cold step counts.
    let mut prove_spec = ProcSpec::new(cfg.tlc_binary_path.as_str());
    prove_spec.policy.wall_timeout = timeout_dur;
    prove_spec.push_arg("--prove");
    prove_spec.push_arg(test_path);
    prove_spec.push_arg("--proof-store");
    prove_spec.push_arg("");
    prove_spec.push_arg("--leaves");
    prove_spec.set_env("TL_PROOF_STORE", "");
    let prove_rep = match run_supervised(&prove_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::None,
                TestStage::Stage3Prove,
                TestFailureReason::ProcFailed(e),
            );
        }
    };
    let observed_steps =
        parse_observed_steps_from_output(prove_rep.stdout.as_slice(), prove_rep.stderr.as_slice());
    let advisory_wall_ms = match prove_rep.elapsed.as_millis_checked() {
        Option::Some(ms) => ms,
        Option::None => 0u64,
    };
    let step_check = StepBudgetCheck {
        budget_steps: budgets.step_budget_for(test_path),
        observed_steps,
        advisory_wall_ms,
    };
    match &header.oracle {
        ParsedOracleAttr::Refuted { anchor } => {
            let has_tag = bytes_contains(prove_rep.stderr.as_slice(), b"error[refuted]")
                || bytes_contains(prove_rep.stdout.as_slice(), b"error[refuted]");
            let has_anchor = bytes_contains(prove_rep.stderr.as_slice(), anchor.as_bytes())
                || bytes_contains(prove_rep.stdout.as_slice(), anchor.as_bytes());
            if !has_tag {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage3Prove,
                        detail: String::from_str("expected `error[refuted]` at Stage 3"),
                    },
                );
            }
            if !has_anchor {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::AnchorNotMatched { expected_anchor: anchor.clone() },
                );
            }
            if !step_check.within_budget() {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::StepBudgetExceeded {
                        budget_steps: step_check.budget_steps,
                        observed_steps: step_check.observed_steps,
                    },
                );
            }
            return SingleTestReport {
                outcome: TestCaseOutcome {
                    test_path: String::from_str(test_path),
                    tier,
                    expected,
                    oracle_matched: true,
                    all_laws_proved: true,
                    main_law: MainLawStatus::NotApplicable,
                    step_budget: Option::Some(step_check),
                    receipt_key: Option::None,
                },
                reached_stage: TestStage::Stage3Prove,
                failure: Option::None,
                checker_status: Option::None,
            };
        }
        ParsedOracleAttr::Unproved { anchor } => {
            let has_tag = bytes_contains(prove_rep.stderr.as_slice(), b"error[unproved]")
                || bytes_contains(prove_rep.stdout.as_slice(), b"error[unproved]");
            let has_anchor = bytes_contains(prove_rep.stderr.as_slice(), anchor.as_bytes())
                || bytes_contains(prove_rep.stdout.as_slice(), anchor.as_bytes());
            if !has_tag {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage3Prove,
                        detail: String::from_str("expected `error[unproved]` at Stage 3"),
                    },
                );
            }
            if !has_anchor {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::AnchorNotMatched { expected_anchor: anchor.clone() },
                );
            }
            if !step_check.within_budget() {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    MainLawStatus::NotApplicable,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::StepBudgetExceeded {
                        budget_steps: step_check.budget_steps,
                        observed_steps: step_check.observed_steps,
                    },
                );
            }
            return SingleTestReport {
                outcome: TestCaseOutcome {
                    test_path: String::from_str(test_path),
                    tier,
                    expected,
                    oracle_matched: true,
                    all_laws_proved: true,
                    main_law: MainLawStatus::NotApplicable,
                    step_budget: Option::Some(step_check),
                    receipt_key: Option::None,
                },
                reached_stage: TestStage::Stage3Prove,
                failure: Option::None,
                checker_status: Option::None,
            };
        }
        _ => {
            if !prove_rep.verdict.is_clean_zero() {
                if bytes_contains(prove_rep.stderr.as_slice(), b"unproved-law")
                    || bytes_contains(prove_rep.stdout.as_slice(), b"unproved")
                {
                    return fail_single_report(
                        test_path,
                        tier,
                        expected,
                        main_law_st,
                        Option::Some(step_check),
                        TestStage::Stage3Prove,
                        TestFailureReason::UnprovedTopLevelLaw {
                            law_path: String::from_str(test_path),
                            status: LeafCheckerStatus::Unproved,
                        },
                    );
                }
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    main_law_st,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::OracleStageMismatch {
                        stage: TestStage::Stage3Prove,
                        detail: String::from_str("Stage 3 `--prove` failed"),
                    },
                );
            }
            if !step_check.within_budget() {
                return fail_single_report(
                    test_path,
                    tier,
                    expected,
                    main_law_st,
                    Option::Some(step_check),
                    TestStage::Stage3Prove,
                    TestFailureReason::StepBudgetExceeded {
                        budget_steps: step_check.budget_steps,
                        observed_steps: step_check.observed_steps,
                    },
                );
            }
        }
    }

    // Stage 4: supervised external kernel replay (fresh process, strict two-axiom policy).
    let mut export_spec = ProcSpec::new(cfg.tlc_binary_path.as_str());
    export_spec.policy.wall_timeout = timeout_dur;
    export_spec.push_arg("--export-ndjson");
    export_spec.push_arg(test_path);
    let export_rep = match run_supervised(&export_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::Some(step_check),
                TestStage::Stage4KernelReplay,
                TestFailureReason::ProcFailed(e),
            );
        }
    };
    if !export_rep.verdict.is_clean_zero() {
        return fail_single_report(
            test_path,
            tier,
            expected,
            main_law_st,
            Option::Some(step_check),
            TestStage::Stage4KernelReplay,
            TestFailureReason::OracleStageMismatch {
                stage: TestStage::Stage4KernelReplay,
                detail: String::from_str("failed to export closed NDJSON stream for Stage 4 replay"),
            },
        );
    }
    let expected_decls = count_ndjson_decls(export_rep.stdout.as_slice());
    let decl_count = if expected_decls > 0u64 {
        expected_decls
    } else {
        cfg.pinned_base.decl_records_count
    };
    let checker_args: &[&[u8]] = match &cfg.checker_pin.kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => {
            &[b"--stdin", b"--stats", b"--strict-axioms"]
        }
        CheckerKind::TlReplay => &[b"replay", b"-"],
        CheckerKind::Nanoda => &[b"--hard", b"-"],
    };
    match supervise_checker(&cfg.checker_pin, checker_args, &cfg.checker_limits, decl_count, true) {
        Result::Ok(_) => {}
        Result::Err(rej) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::Some(step_check),
                TestStage::Stage4KernelReplay,
                TestFailureReason::ReplaySupervisorRejected(rej),
            );
        }
    }
    let checker_status = LeafCheckerStatus::from_receipt_meta(
        &cfg.checker_pin.kind,
        CheckMode::FreshProcess,
        SupervisedExitClass::Accepted,
    );

    // Stage 5: native build and supervised execution (skip execution if test defines no `fn main`).
    if !header.defines_main {
        return SingleTestReport {
            outcome: TestCaseOutcome {
                test_path: String::from_str(test_path),
                tier,
                expected,
                oracle_matched: true,
                all_laws_proved: true,
                main_law: main_law_st,
                step_budget: Option::Some(step_check),
                receipt_key: Option::None,
            },
            reached_stage: TestStage::Stage4KernelReplay,
            failure: Option::None,
            checker_status: Option::Some(checker_status),
        };
    }

    let mut exe_path = String::from_str(test_path);
    exe_path.push_str(".test.out");
    let mut build_spec = ProcSpec::new(cfg.tlc_binary_path.as_str());
    build_spec.policy.wall_timeout = timeout_dur;
    build_spec.push_arg("--build");
    build_spec.push_arg(test_path);
    build_spec.push_arg(exe_path.as_str());
    let build_rep = match run_supervised(&build_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::Some(step_check),
                TestStage::Stage5NativeRun,
                TestFailureReason::ProcFailed(e),
            );
        }
    };
    if !build_rep.verdict.is_clean_zero() {
        return fail_single_report(
            test_path,
            tier,
            expected,
            main_law_st,
            Option::Some(step_check),
            TestStage::Stage5NativeRun,
            TestFailureReason::OracleStageMismatch {
                stage: TestStage::Stage5NativeRun,
                detail: String::from_str("Stage 5 `--build` failed"),
            },
        );
    }

    let mut run_spec = ProcSpec::new(exe_path.as_str());
    run_spec.policy.wall_timeout = timeout_dur;
    let run_res = run_supervised(&run_spec);
    let _ = remove_file(exe_path.as_str());
    let run_rep = match run_res {
        Result::Ok(r) => r,
        Result::Err(e) => {
            return fail_single_report(
                test_path,
                tier,
                expected,
                main_law_st,
                Option::Some(step_check),
                TestStage::Stage5NativeRun,
                TestFailureReason::ProcFailed(e),
            );
        }
    };
    let native_ok = match &header.oracle {
        ParsedOracleAttr::Pass | ParsedOracleAttr::UnsoundAccepted => {
            verdict_matches_exit(run_rep.verdict, header.expected_run_exit)
        }
        ParsedOracleAttr::RunTrap => verdict_is_hardware_trap(run_rep.verdict),
        _ => false,
    };
    if !native_ok {
        let exp_exit = match &header.oracle {
            ParsedOracleAttr::RunTrap => Option::None,
            _ => Option::Some(header.expected_run_exit),
        };
        return fail_single_report(
            test_path,
            tier,
            expected,
            main_law_st,
            Option::Some(step_check),
            TestStage::Stage5NativeRun,
            TestFailureReason::NativeRunMismatch {
                observed: run_rep.verdict,
                expected_exit: exp_exit,
            },
        );
    }
    SingleTestReport {
        outcome: TestCaseOutcome {
            test_path: String::from_str(test_path),
            tier,
            expected,
            oracle_matched: true,
            all_laws_proved: true,
            main_law: main_law_st,
            step_budget: Option::Some(step_check),
            receipt_key: Option::None,
        },
        reached_stage: TestStage::Stage5NativeRun,
        failure: Option::None,
        checker_status: Option::Some(checker_status),
    }
}

/// Evaluates the `known_unsound_cases` and `main_law_waivers` ratchets over completed test outcomes
/// using `tools::policy::ratchets::evaluate_ratchet`, surfacing `RatchetVerdict::Tighten` when
/// actual counts drop strictly below `tests/budgets.toml` caps.
pub fn evaluate_suite_ratchets(
    budgets: &BudgetsManifest,
    observed_unsound_cases: u64,
    observed_main_waivers: u64,
) -> (verdicts: (RatchetVerdict, RatchetVerdict)) with Alloc
    ensures verdicts.0.passed() <==> (observed_unsound_cases <= budgets.known_unsound_cap)
    ensures verdicts.1.passed() <==> (observed_main_waivers <= budgets.main_law_waivers_cap)
{
    let unsound_spec = RatchetSpec {
        name: String::from_str("known_unsound_cases"),
        max_allowed: budgets.known_unsound_cap,
    };
    let waiver_spec = RatchetSpec {
        name: String::from_str("main_law_waivers"),
        max_allowed: budgets.main_law_waivers_cap,
    };
    let v_unsound = evaluate_ratchet(&unsound_spec, observed_unsound_cases);
    let v_waiver = evaluate_ratchet(&waiver_spec, observed_main_waivers);
    (v_unsound, v_waiver)
}

/// Discovers and runs the full 5-stage test suite across `tests/L0_prim..L6_apps`, `tests/K_unsound`,
/// `tests/certs`, `tests/zero_cost`, `tests/store`, and `tests/checker_corpus` (including
/// `tests/checker_corpus/manifest.toml` validation), enforcing deterministic step budgets, zero
/// `main_law` waivers, and the falling `known_unsound_cases` ratchet.
pub fn run_test_suite(
    cfg: &TestRunnerConfig,
    budgets: &BudgetsManifest,
    benches: Vec<BenchRecordView>,
) -> (rep: Result<TestSuiteReport, OsError>) with SupervisorOs + World + Alloc + Steps + Trace + div
    requires runner_config_is_strict_spec(cfg)
    ensures match &rep {
        Result::Ok(r) => (r.passed_cases + r.failed_cases == r.reports.len())
            && ((r.observed_unsound_cases as Nat)
                == known_unsound_count_spec(r.outcome_view.all_cases().view()))
            && ((r.observed_main_waivers as Nat)
                == main_law_waiver_count_spec(r.outcome_view.all_cases().view())),
        Result::Err(_) => true,
    }
{
    // Validate `tests/checker_corpus/manifest.toml` when present under `cfg.tests_root`.
    let mut manifest_path = String::from_str(cfg.tests_root.as_str());
    manifest_path.push_str("/checker_corpus/manifest.toml");
    if r#exists(manifest_path.as_str()) {
        let mtext = read_to_string(manifest_path.as_str())?;
        if !bytes_contains(mtext.as_bytes(), b"suite_id")
            || !bytes_contains(mtext.as_bytes(), b"ndjson_format_version")
        {
            return Result::Err(OsError::from_errno(EINVAL));
        }
    }

    // Discover `.tl` test files deterministically under `cfg.tests_root`.
    let mut discovered: Vec<String> = Vec::new();
    let mut find_spec = ProcSpec::new("/usr/bin/find");
    find_spec.policy.wall_timeout = Duration::from_secs(cfg.test_timeout_secs);
    find_spec.push_arg(cfg.tests_root.as_str());
    find_spec.push_arg("-type");
    find_spec.push_arg("f");
    find_spec.push_arg("-name");
    find_spec.push_arg("*.tl");
    if let Result::Ok(find_rep) = run_supervised(&find_spec) {
        if find_rep.verdict.is_clean_zero() {
            let out_bs = find_rep.stdout.as_slice();
            let mut pos: usize = 0usize;
            while pos < out_bs.len()
                invariant pos <= out_bs.len()
                decreases out_bs.len() - pos
            {
                let mut end = pos;
                while end < out_bs.len() && out_bs[end] != b'\n'
                    invariant pos <= end && end <= out_bs.len()
                    decreases out_bs.len() - end
                {
                    end += 1usize;
                }
                let line = trim_ascii_slice(&out_bs[pos..end]);
                if line.len() > 0usize {
                    let p_str = bytes_to_string_lossy(line);
                    if p_str.len() > 0usize && !contains_string(discovered.as_slice(), p_str.as_str()) {
                        discovered.push(p_str);
                    }
                }
                pos = if end < out_bs.len() { end + 1usize } else { out_bs.len() };
            }
        }
    }
    // Also include any existing test paths explicitly registered in `budgets.per_test_step_budgets`.
    let mut budget_keys: Vec<String> = Vec::new();
    budgets.per_test_step_budgets.for_each(|k: &String, _v: &u64| {
        budget_keys.push(k.clone());
    });
    for bi in 0usize..budget_keys.len() {
        let p = budget_keys[bi].as_str();
        if p.len() > 0usize && r#exists(p) && !contains_string(discovered.as_slice(), p) {
            discovered.push(budget_keys[bi].clone());
        }
    }

    // Sort discovered paths deterministically.
    let n_disc = discovered.len();
    let mut si: usize = 1usize;
    while si < n_disc
        invariant si <= n_disc && discovered.len() == n_disc
        decreases n_disc - si
    {
        let mut sj: usize = si;
        while sj > 0usize
            invariant sj <= si && si < n_disc && discovered.len() == n_disc
            decreases sj
        {
            if cmp_bytes_lex(
                discovered[sj - 1usize].as_bytes(),
                discovered[sj].as_bytes(),
            ) == Ordering::Greater
            {
                discovered.swap(sj - 1usize, sj);
                sj -= 1usize;
            } else {
                break;
            }
        }
        si += 1usize;
    }

    let mut reports: Vec<SingleTestReport> = Vec::new();
    let mut outcome_cases: Vec<TestCaseOutcome> = Vec::new();
    let mut passed_cases: usize = 0usize;
    let mut failed_cases: usize = 0usize;
    for i in 0usize..discovered.len()
        invariant passed_cases + failed_cases == reports.len()
    {
        Steps::tick(1u64);
        let p = discovered[i].as_str();
        let matches_filter = match &cfg.filter_prefix {
            Option::Some(pref) => bytes_contains(p.as_bytes(), pref.as_bytes()),
            Option::None => true,
        };
        if matches_filter && !p.is_empty() {
            if let Option::Some(tier) = infer_tier_from_path(p) {
                let single = run_single_test(cfg, budgets, p, tier);
                if single.passed() {
                    passed_cases += 1usize;
                } else {
                    failed_cases += 1usize;
                }
                outcome_cases.push(clone_test_case_outcome(&single.outcome));
                reports.push(single);
            }
        }
    }

    let outcome_view = TestOutcomeView::from_results(outcome_cases, benches);
    let observed_unsound_cases = outcome_view.known_unsound_count();
    let observed_main_waivers = outcome_view.main_law_waiver_count();
    let (unsound_ratchet, main_waiver_ratchet) =
        evaluate_suite_ratchets(budgets, observed_unsound_cases, observed_main_waivers);

    Result::Ok(TestSuiteReport {
        reports,
        unsound_ratchet,
        main_waiver_ratchet,
        observed_unsound_cases,
        observed_main_waivers,
        passed_cases,
        failed_cases,
        outcome_view,
    })
}

// ---- Structural & Soundness Laws --------------------------------------------------------------------

/// Normal exit `0` matches `verdict_matches_exit(_, 0)` iff `ProcVerdict::ExitedZero`; `SIGABRT`
/// and timeouts never pass as exit `0` (`WIFEXITED`-first).
#[simp]
pub law signal_never_matches_exit_zero(sig: u8, core_dumped: bool)
    ensures !verdict_matches_exit(ProcVerdict::KilledBySignal { sig, core_dumped }, 0u8)
        && !verdict_matches_exit(ProcVerdict::TimedOut, 0u8)
    by crush([verdict_matches_exit]);

/// Normal process exits (`ExitedZero`, `NonZeroExit`) and `TimedOut` never satisfy `run_trap`.
#[simp]
pub law normal_exit_never_hardware_trap(c: u8)
    ensures !verdict_is_hardware_trap(ProcVerdict::ExitedZero)
        && !verdict_is_hardware_trap(ProcVerdict::NonZeroExit(c))
        && !verdict_is_hardware_trap(ProcVerdict::TimedOut)
    by crush([verdict_is_hardware_trap]);

/// Under Tactile's zero-waiver policy, any `TestFileHeader` with an uncounted waiver yields
/// `MainLawStatus::Missing` and is never silently accepted.
#[simp]
pub law uncounted_waiver_always_rejected(h: &TestFileHeader)
    requires h.has_uncounted_waiver
    ensures check_main_law_zero_waivers(h) == MainLawStatus::Missing
    by crush([check_main_law_zero_waivers]);

/// `TestSuiteReport::suite_passed` requires zero failed test cases AND passing `known_unsound_cases`
/// and `main_law_waivers` ratchets.
#[simp]
pub law suite_passed_requires_all_checks_and_ratchets(r: &TestSuiteReport)
    ensures r.suite_passed()
        <==> (r.failed_cases == 0usize
            && r.unsound_ratchet.passed()
            && r.main_waiver_ratchet.passed())
    by crush([TestSuiteReport::suite_passed]);
