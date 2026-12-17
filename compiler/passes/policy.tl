//! `on_uncertified = "drop-pass" | "fail"` policy handler and `dropped_passes = 0` ratchet
//! enforcement (`compiler/passes/policy.tl`).
//!
//! - Parses and models the manifest `[pipeline]` setting `on_uncertified = "drop-pass" | "fail"`.
//! - Under `UncertifiedPolicy::DropPass`, when an optimization pass refuses or fails native/kernel
//!   certification for function `fun`, emits a structured `DiagSeverity::Warning` diagnostic
//!   (`DIAG_CODE_PASS_DROPPED = "pass-dropped"`) through `ir::pass::Diag`, records a
//!   `DroppedPassRecord` incrementing the build's `dropped_passes` counter, and directs the pass
//!   manager to recompile `fun` without that pass.
//! - Under `UncertifiedPolicy::Fail`, emits a fatal `DiagSeverity::Error` diagnostic
//!   (`DIAG_CODE_PASS_UNCERTIFIED = "pass-uncertified"`) and aborts compilation immediately.
//! - Enforces the `[ratchets]` `dropped_passes = 0` ceiling (`check_dropped_passes_ratchet`) so
//!   verified CI and release builds never silently drop an optimization pass.

use derive::copy::derive;
use door::types::{CertErr, DiagSeverity, Diagnostic, FunId};
use ir::pass::{Diag, PassErr};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::fmt::Display;
use std::hash::Hash;

// ---- Canonical Diagnostic & Ratchet Identifiers -----------------------------------------------------

/// Diagnostic code emitted as a `Warning` whenever `on_uncertified = "drop-pass"` drops a pass.
pub const DIAG_CODE_PASS_DROPPED: &'static str = "pass-dropped";

/// Diagnostic code emitted as an `Error` when `on_uncertified = "fail"` refuses an uncertified pass.
pub const DIAG_CODE_PASS_UNCERTIFIED: &'static str = "pass-uncertified";

/// Diagnostic code emitted when total `dropped_passes` exceeds the manifest `[ratchets]` budget.
pub const DIAG_CODE_RATCHET_EXCEEDED: &'static str = "dropped-passes-ratchet";

/// Manifest `[ratchets]` metric key tracking dropped passes (`dropped_passes = 0`).
pub const RATCHET_NAME_DROPPED_PASSES: &'static str = "dropped_passes";

/// Default verified-build `[ratchets]` ceiling for `dropped_passes` (`0`).
pub const DEFAULT_DROPPED_PASSES_BUDGET: u64 = 0u64;

// ---- Policy & Refusal Record Types ------------------------------------------------------------------

/// Manifest `[pipeline]` `on_uncertified` policy.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum UncertifiedPolicy {
    /// Drop the offending optimization pass for the affected function, emit a counted warning
    /// (`DIAG_CODE_PASS_DROPPED`), and recompile the function without that pass.
    DropPass,
    /// Abort compilation immediately with `DIAG_CODE_PASS_UNCERTIFIED`.
    Fail,
}

impl Default for UncertifiedPolicy {
    open(pub) fn default() -> (p: UncertifiedPolicy)
        ensures p == UncertifiedPolicy::DropPass
    {
        UncertifiedPolicy::DropPass
    }
}

impl UncertifiedPolicy {
    /// Parses the manifest string `"drop-pass"` or `"fail"`.
    pub open(pub) fn parse(raw: &str) -> (res: Option<UncertifiedPolicy>)
        ensures match res {
            Option::Some(UncertifiedPolicy::DropPass) => raw == "drop-pass",
            Option::Some(UncertifiedPolicy::Fail) => raw == "fail",
            Option::None => raw != "drop-pass" && raw != "fail",
        }
    {
        if raw == "drop-pass" {
            Option::Some(UncertifiedPolicy::DropPass)
        } else if raw == "fail" {
            Option::Some(UncertifiedPolicy::Fail)
        } else {
            Option::None
        }
    }

    /// Canonical manifest string spelling (`"drop-pass"` or `"fail"`).
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures match self {
            UncertifiedPolicy::DropPass => s == "drop-pass",
            UncertifiedPolicy::Fail => s == "fail",
        }
    {
        match self {
            UncertifiedPolicy::DropPass => "drop-pass",
            UncertifiedPolicy::Fail => "fail",
        }
    }
}

/// Specific reason a pass failed or refused certification on one function.
pub enum DropReason {
    /// Pass itself returned `Result::Err(PassErr)`.
    PassRefused(PassErr),
    /// Native `pcb/native` pre-check (and bisection) refused the pass's witness at `(blk, at)`.
    NativePrecheckRefused {
        /// Raw `pcb_checker_kind_t` tag (`pcb_native.h`).
        checker_kind: u32,
        /// Raw `pcb_refusal_locus_t` tag pinpointing the refusal (`pcb_native.h`).
        locus: u32,
        /// Offending target block ID (`u32::MAX` if N/A).
        blk: u32,
        /// Offending instruction / walk / fact index.
        at: u32,
    },
    /// Supervised external kernel checker (`door::certify_by` / `certify_bytes`) refused.
    KernelCertRefused(CertErr),
    /// Witness composition fallback split failed to certify the isolated pass.
    CompositionFallbackFailed,
}

impl Drop for DropReason {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            DropReason::PassRefused(err) => {
                let _ = err;
            }
            DropReason::KernelCertRefused(err) => {
                let _ = err;
            }
            DropReason::NativePrecheckRefused { .. } | DropReason::CompositionFallbackFailed => {}
        }
    }
}

/// Audit record of one pass dropped under `UncertifiedPolicy::DropPass`, counted by the
/// `[ratchets]` `dropped_passes = 0` metric.
#[derive(Clone, Eq)]
pub struct DroppedPassRecord {
    /// Canonical item path of the dropped pass (e.g. `"my_opts::MulPow2"`).
    pub pass_path: String,
    /// Pipeline stage label (e.g. `"mir"`, `"a64"`, `"x64"`).
    pub stage: String,
    /// Function identifier on which the pass was dropped.
    pub fun: FunId,
    /// Structured `Warning` diagnostic emitted via `Diag::report`.
    pub diag: Diagnostic,
}

impl Drop for DroppedPassRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DroppedPassRecord {
            pass_path,
            stage,
            fun: _,
            diag,
        } = self;
        let _ = (pass_path, stage, diag);
    }
}

/// Outcome returned by `handle_uncertified_pass` instructing the pass manager how to proceed.
pub enum PolicyAction {
    /// Drop the pass for this function and re-run the stage without it (`DropPass`).
    DroppedAndRecompile,
    /// Abort compilation immediately with fatal diagnostic `diag` (`Fail`).
    AbortBuild(Diagnostic),
}

impl Drop for PolicyAction {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            PolicyAction::DroppedAndRecompile => {}
            PolicyAction::AbortBuild(d) => {
                let _ = d;
            }
        }
    }
}

/// Mutable policy and `[ratchets]` `dropped_passes` accumulator owned by `PassManager`.
#[derive(Clone, Eq)]
pub struct DropPolicyState {
    /// Active manifest `on_uncertified` setting.
    pub policy: UncertifiedPolicy,
    /// Manifest `[ratchets]` ceiling for `dropped_passes` (default `0`).
    pub ratchet_budget: u64,
    /// Every dropped-pass warning recorded during this build.
    pub dropped: Vec<DroppedPassRecord>,
}

impl Drop for DropPolicyState {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DropPolicyState {
            policy: _,
            ratchet_budget: _,
            dropped,
        } = self;
        let _ = dropped;
    }
}

impl DropPolicyState {
    /// Creates a fresh `DropPolicyState` with `policy` and `ratchet_budget` (typically `0`).
    pub fn new(policy: UncertifiedPolicy, ratchet_budget: u64) -> (st: DropPolicyState)
        ensures st.policy == policy
            && st.ratchet_budget == ratchet_budget
            && st.dropped_count() == 0u64
    {
        DropPolicyState {
            policy,
            ratchet_budget,
            dropped: Vec::new(),
        }
    }

    /// Number of pass drops recorded so far (the live value of the `dropped_passes` metric).
    pub open(pub) fn dropped_count(&self) -> (n: u64)
        ensures (n as Nat) == self.dropped.view().len()
    {
        self.dropped.len() as u64
    }

    /// Whether current drops remain within `self.ratchet_budget`.
    pub open(pub) fn within_ratchet(&self) -> (ok: bool)
        ensures ok <==> (self.dropped_count() <= self.ratchet_budget)
    {
        self.dropped_count() <= self.ratchet_budget
    }
}

/// Summary of the `dropped_passes` ratchet check at the end of a build.
#[derive(Clone, Eq)]
pub struct RatchetReport {
    /// Total number of dropped optimization passes across all functions in the build.
    pub dropped_passes: u64,
    /// Configured `[ratchets]` ceiling (`0` for verified builds).
    pub budget: u64,
    /// Whether `dropped_passes <= budget`.
    pub within_budget: bool,
    /// Detailed records of every dropped pass.
    pub records: Vec<DroppedPassRecord>,
}

impl Drop for RatchetReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RatchetReport {
            dropped_passes: _,
            budget: _,
            within_budget: _,
            records,
        } = self;
        let _ = records;
    }
}

// ---- Ghost Policy Specifications --------------------------------------------------------------------

/// Ghost specification of the `dropped_passes` ratchet invariant.
pub open(pub) ghost fn policy_ratchet_ok(st: &DropPolicyState) -> Prop {
    st.dropped.view().len() <= (st.ratchet_budget as Nat)
}

// ---- Policy Handling & Ratchet Enforcement Entry Points ---------------------------------------------

/// Formats a structured `Warning` (`DropPass`) or `Error` (`Fail`) diagnostic describing why
/// `pass_path` in `stage` was uncertified for function `fun`.
pub fn format_uncertified_diag(
    policy: UncertifiedPolicy,
    stage: &str,
    pass_path: &str,
    fun: FunId,
    reason: &DropReason,
) -> (d: Diagnostic) with Alloc
    ensures match policy {
        UncertifiedPolicy::DropPass => d.severity == DiagSeverity::Warning
            && d.code.view() == DIAG_CODE_PASS_DROPPED.view(),
        UncertifiedPolicy::Fail => d.severity == DiagSeverity::Error
            && d.code.view() == DIAG_CODE_PASS_UNCERTIFIED.view(),
    }
{
    let (severity, code_str) = match policy {
        UncertifiedPolicy::DropPass => (DiagSeverity::Warning, DIAG_CODE_PASS_DROPPED),
        UncertifiedPolicy::Fail => (DiagSeverity::Error, DIAG_CODE_PASS_UNCERTIFIED),
    };

    let mut message = String::new();
    match policy {
        UncertifiedPolicy::DropPass => {
            message.push_str("dropping uncertified pass `");
        }
        UncertifiedPolicy::Fail => {
            message.push_str("uncertified pass `");
        }
    }
    message.push_str(pass_path);
    message.push_str("` in stage `");
    message.push_str(stage);
    message.push_str("` for function ");
    let _ = Display::fmt(&fun, &mut message);
    message.push_str(": ");

    match reason {
        DropReason::PassRefused(err) => {
            message.push_str("pass refused (");
            message.push_str(err.diag.code.as_str());
            message.push_str("): ");
            message.push_str(err.diag.message.as_str());
        }
        DropReason::NativePrecheckRefused {
            checker_kind,
            locus,
            blk,
            at,
        } => {
            message.push_str("native pre-check refused (checker=");
            let _ = Display::fmt(checker_kind, &mut message);
            message.push_str(", locus=");
            let _ = Display::fmt(locus, &mut message);
            message.push_str(", blk=");
            let _ = Display::fmt(blk, &mut message);
            message.push_str(", at=");
            let _ = Display::fmt(at, &mut message);
            message.push(')');
        }
        DropReason::KernelCertRefused(cert_err) => {
            message.push_str("supervised kernel checker refused certificate: ");
            match cert_err {
                CertErr::Kernel(k) => {
                    message.push_str(k.detail.as_str());
                }
                CertErr::WalkStopped { loc, diag } => {
                    message.push_str("walk stopped at blk=");
                    let _ = Display::fmt(&loc.blk, &mut message);
                    message.push_str(" at=");
                    let _ = Display::fmt(&loc.at, &mut message);
                    message.push_str(": ");
                    message.push_str(diag.message.as_str());
                }
                CertErr::MissingFactThm { fun: _, site, loc: _ } => {
                    message.push_str("missing NoTrap fact theorem for site @");
                    let _ = Display::fmt(site, &mut message);
                }
                CertErr::MissingRuleThm { rule: _, loc: _ } => {
                    message.push_str("missing cited #[rule] theorem");
                }
                CertErr::CheckerNotSound { checker: _ } => {
                    message.push_str("checker sound_fun theorem missing or invalid");
                }
                CertErr::StatementMismatch { .. } => {
                    message.push_str("certificate statement digest mismatch");
                }
                CertErr::CalleeIfaceMismatch { callee, .. } => {
                    message.push_str("callee machine-interface mismatch for ");
                    let _ = Display::fmt(callee, &mut message);
                }
                CertErr::IncompleteLink { missing } => {
                    message.push_str("incomplete link missing ");
                    let _ = Display::fmt(&missing.len(), &mut message);
                    message.push_str(" function certificate(s)");
                }
                CertErr::LayoutMismatch { sym: _, off, diag } => {
                    message.push_str("layout mismatch at offset ");
                    let _ = Display::fmt(off, &mut message);
                    message.push_str(": ");
                    message.push_str(diag.message.as_str());
                }
                CertErr::Diagnostic(diag) => {
                    message.push_str(diag.message.as_str());
                }
            }
        }
        DropReason::CompositionFallbackFailed => {
            message.push_str("witness composition fallback split failed to certify pass");
        }
    }

    let help = match policy {
        UncertifiedPolicy::DropPass => Option::Some(String::from_str(
            "recompiling function without this pass; fix the pass witness or set `on_uncertified = \"fail\"` to abort immediately",
        )),
        UncertifiedPolicy::Fail => Option::Some(String::from_str(
            "fix the pass witness or temporarily set `on_uncertified = \"drop-pass\"` during local iteration",
        )),
    };

    Diagnostic {
        code: String::from_str(code_str),
        severity,
        message,
        span: Option::None,
        obligation: Option::None,
        help,
    }
}

/// Handles an uncertified or refusing pass according to `state.policy`.
///
/// - Under `UncertifiedPolicy::DropPass`: emits a counted `Warning` (`DIAG_CODE_PASS_DROPPED`) via
///   `Diag::report`, appends a `DroppedPassRecord` incrementing `state.dropped_count()` by 1, and
///   returns `PolicyAction::DroppedAndRecompile`.
/// - Under `UncertifiedPolicy::Fail`: emits a fatal `Error` (`DIAG_CODE_PASS_UNCERTIFIED`) via
///   `Diag::report`, leaves `state.dropped_count()` unchanged, and returns
///   `PolicyAction::AbortBuild`.
pub fn handle_uncertified_pass(
    state: &mut DropPolicyState,
    stage: &str,
    pass_path: &str,
    fun: FunId,
    reason: DropReason,
) -> (act: PolicyAction) with Diag + Alloc
    ensures match state.policy {
        UncertifiedPolicy::DropPass => state.dropped_count() == old(state).dropped_count() + 1u64,
        UncertifiedPolicy::Fail => state.dropped_count() == old(state).dropped_count(),
    }
{
    let diag = format_uncertified_diag(state.policy, stage, pass_path, fun, &reason);
    match state.policy {
        UncertifiedPolicy::DropPass => {
            Diag::report(diag.clone());
            state.dropped.push(DroppedPassRecord {
                pass_path: String::from_str(pass_path),
                stage: String::from_str(stage),
                fun,
                diag,
            });
            PolicyAction::DroppedAndRecompile
        }
        UncertifiedPolicy::Fail => {
            Diag::report(diag.clone());
            PolicyAction::AbortBuild(diag)
        }
    }
}

/// Evaluates the `[ratchets]` `dropped_passes` gate at build completion.
///
/// Returns `Result::Ok(report)` when `state.dropped_count() <= state.ratchet_budget`; otherwise
/// emits a `DIAG_CODE_RATCHET_EXCEEDED` error through `Diag::report` and returns `Result::Err`.
pub fn check_dropped_passes_ratchet(
    state: &DropPolicyState,
) -> (r: Result<RatchetReport, Diagnostic>) with Diag + Alloc
    ensures match r {
        Result::Ok(rep) => rep.within_budget
            && rep.dropped_passes == state.dropped_count()
            && rep.budget == state.ratchet_budget
            && policy_ratchet_ok(state),
        Result::Err(d) => !policy_ratchet_ok(state)
            && d.severity == DiagSeverity::Error
            && d.code.view() == DIAG_CODE_RATCHET_EXCEEDED.view(),
    }
{
    let dropped_passes = state.dropped_count();
    let budget = state.ratchet_budget;
    if dropped_passes <= budget {
        let mut records: Vec<DroppedPassRecord> = Vec::with_capacity(state.dropped.len());
        for i in 0usize..state.dropped.len()
            invariant records.len() == i
        {
            records.push(state.dropped[i].clone());
        }
        Result::Ok(RatchetReport {
            dropped_passes,
            budget,
            within_budget: true,
            records,
        })
    } else {
        let mut msg = String::from_str("ratchet `");
        msg.push_str(RATCHET_NAME_DROPPED_PASSES);
        msg.push_str("` exceeded: ");
        let _ = Display::fmt(&dropped_passes, &mut msg);
        msg.push_str(" pass(es) dropped, budget is ");
        let _ = Display::fmt(&budget, &mut msg);
        let diag = Diagnostic {
            code: String::from_str(DIAG_CODE_RATCHET_EXCEEDED),
            severity: DiagSeverity::Error,
            message: msg,
            span: Option::None,
            obligation: Option::None,
            help: Option::Some(String::from_str(
                "fix the dropped optimization pass witnesses so verified builds keep `dropped_passes = 0`",
            )),
        };
        Diag::report(diag.clone());
        Result::Err(diag)
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Under the default verified-build budget (`dropped_passes = 0`), the ratchet passes iff
/// zero passes were dropped across the entire build.
pub law zero_budget_requires_no_drops(st: DropPolicyState)
    requires st.ratchet_budget == DEFAULT_DROPPED_PASSES_BUDGET
    ensures policy_ratchet_ok(&st) <==> (st.dropped.view().len() == 0)
    by crush([policy_ratchet_ok]);

/// `UncertifiedPolicy::parse` round-trips every `UncertifiedPolicy::as_str` value.
pub law uncertified_policy_roundtrip(p: UncertifiedPolicy)
    ensures UncertifiedPolicy::parse(p.as_str()) == Option::Some(p)
    by crush([UncertifiedPolicy::parse, UncertifiedPolicy::as_str]);
