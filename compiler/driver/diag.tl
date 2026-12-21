//! Rustc-layout diagnostic renderer, error-code table, fix-its, hidden-callee hints, and
//! two-kind counterexample formatting (`compiler/driver/diag.tl`).
//!
//! - **Reports ALL failures per run:** `DiagBatch` accumulates every error and warning without
//!   stopping on the first failure.
//! - **Canonical codes:**
//!   - `error[refuted]` when `pcb/native` (`run_fun`) produces a concrete counterexample run;
//!   - `error[unproved]` when annotations or automation are too weak;
//!   - kebab-case check-time and policy codes (`div-in-law`, `calc-step`, `cost-line`, `macro-call`,
//!     `clause-order`, `result-in-body`, `undeclared-div`, `impl-requires`, `invariant-pub-field`,
//!     `open-ghost-fn`, `ambiguous-hint`, `closed-body-unfold`, `pass-dropped`, `pass-uncertified`,
//!     etc.).
//! - **Two-kind counterexamples:**
//!   - `Counterexample::ConcreteRun` — produced ONLY by `pcb/native` on an input meeting `requires`
//!     whose actual execution breaks `ensures` or safety; renders strictly as `= run: ..`.
//!   - `Counterexample::AdmittedState` — a falsifying state at a program point admitted by weak
//!     invariants, unframed variables, or a hidden callee's contract; ALWAYS labelled
//!     `(no run produced it)` and rendered strictly as `= state: ..` (never `= run:`).
//! - **Structured rustc-layout fields:** `= obligation:` (zero `#k` ordinals),
//!   `= run:` or `= state:`, `= needs:`, `= knows:`, `= callee:`, `= cost:`, and `= help:` (naming
//!   missing lemmas and the `#![auto(..)]` rule set that supplies them, plus machine-applicable
//!   fix-its).
//! - All goals and expressions print in Tactile source syntax via `compiler::model::delab` (ASCII,
//!   12-hex-digit hashes, zero `#k` ordinals on obligation labels).

use compiler::front::hir::{FrontDiagCode, OpenScope};
use compiler::model::delab::{DelabCfg, delab_term_to_string};
use door::api::{Env, TermArena, TermId};
use door::types::{
    DiagSeverity, Diagnostic, DoorDiag, ObLabel, SourceSpan, has_no_hash_ordinal,
    ob_label_text_spec,
};
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Prop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::fmt::{Display, FmtError, Write};
use tactics_api::attrs::simp;

// ---- Canonical Diagnostic Code Strings --------------------------------------------------------------

/// Verification failure backed by a concrete `pcb/native` counterexample run (`error[refuted]`).
pub const DIAG_CODE_REFUTED: &'static str = "refuted";

/// Verification failure where annotations or automation are insufficient (`error[unproved]`).
pub const DIAG_CODE_UNPROVED: &'static str = "unproved";

/// Law calls a `div` function directly instead of `forall r: T { f(x) returns r ==> .. }`.
pub const DIAG_CODE_DIV_IN_LAW: &'static str = "div-in-law";

/// `calc` step is not one rewrite by the cited law (`0` or `>= 2` matches).
pub const DIAG_CODE_CALC_STEP: &'static str = "calc-step";

/// Hand-written, unparseable, unbacked, or stale `/// cost:` line.
pub const DIAG_CODE_COST_LINE: &'static str = "cost-line";

/// Rust-habit macro call `name!(..)` rejected by the lexer.
pub const DIAG_CODE_MACRO_CALL: &'static str = "macro-call";

/// Maps a front-end `FrontDiagCode` to its canonical kebab-case string (`error[<code>]`).
///
/// Normalizes `FrontDiagCode::DivCallWithoutReturns` to `DIAG_CODE_DIV_IN_LAW` (`"div-in-law"`)
///, and delegates every other variant to `FrontDiagCode::as_str`.
pub open(pub) fn front_diag_code_str(code: FrontDiagCode) -> (s: &'static str)
    ensures !s.is_empty()
{
    match code {
        FrontDiagCode::DivCallWithoutReturns => DIAG_CODE_DIV_IN_LAW,
        FrontDiagCode::CalcStep => DIAG_CODE_CALC_STEP,
        FrontDiagCode::CostLine => DIAG_CODE_COST_LINE,
        FrontDiagCode::MacroCall => DIAG_CODE_MACRO_CALL,
        other => other.as_str(),
    }
}

/// Canonical severity header word rendered at the start of a rustc-layout diagnostic.
pub open(pub) fn severity_prefix(sev: DiagSeverity) -> (s: &'static str)
    ensures !s.is_empty()
{
    match sev {
        DiagSeverity::Error => "error",
        DiagSeverity::Warning => "warning",
        DiagSeverity::Note => "note",
        DiagSeverity::Help => "help",
    }
}

// ---- Two-Kind Counterexamples ---------------------------------------------------------

/// Concrete counterexample run produced ONLY by the native Core evaluator (`pcb/native` `run_fun`)
/// on inputs satisfying `requires` whose actual output breaks `ensures` or safety.
///
/// Printed strictly as `= run: <fn_name>(<input_args>) returns <actual_output>, and <violated_clause>`.
pub struct ConcreteRunCex {
    /// Source function name executed by `pcb/native` (e.g. `"find"`).
    pub fn_name: String,
    /// Rendered source-syntax input arguments satisfying `requires` (e.g. `"[1, 3], 3"`).
    pub input_args: String,
    /// Rendered actual output produced by `pcb/native` `run_fun` (e.g. `"None"`).
    pub actual_output: String,
    /// Rendered violated postcondition or safety predicate (e.g. `"xs[1] == 3"`).
    pub violated_clause: String,
    /// Optional explanatory line pointing at the failing arm or statement.
    pub branch_explanation: Option<String>,
}

impl Drop for ConcreteRunCex {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ConcreteRunCex {
            fn_name,
            input_args,
            actual_output,
            violated_clause,
            branch_explanation,
        } = self;
        let _ = (fn_name, input_args, actual_output, violated_clause, branch_explanation);
    }
}

/// Why an `AdmittedStateCex` is admitted by the proof context at its program point.
pub enum AdmissionReason {
    /// A variable changes inside a loop, so an enclosing `requires` or outer fact is not framed.
    LoopHeadUnframed {
        /// Mutated variable name (e.g. `"groups"`).
        var_name: String,
        /// Unframed fact text (e.g. `"groups.len() == n"`).
        unframed_fact: String,
        /// Optional source line where the unframed fact originated.
        origin_line: Option<u32>,
    },
    /// An existing loop or handler invariant is too weak to exclude the state.
    WeakInvariant {
        /// Label or description of the weak invariant.
        invariant_name: String,
        /// Explanation of what the invariant fails to constrain.
        detail: String,
    },
    /// A closed or opaque callee's contract allows the returned value in the admitted state.
    HiddenCalleeContract {
        /// Callee path (e.g. `"Vec::update"` or `"helper"`).
        callee_path: String,
        /// Current body-unfolding scope of the callee.
        open_scope: OpenScope,
        /// Rendered contract summary (`ensures` clauses visible at the call site).
        contract_summary: String,
        /// Return value allowed by the callee's contract in this admitted state.
        allowed_output: String,
    },
    /// No local hypothesis bounds the relevant expression at this program point.
    UnboundedTerm {
        /// Missing bound fact (e.g. `"x <= 255"`).
        missing_bound: String,
    },
}

impl Drop for AdmissionReason {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            AdmissionReason::LoopHeadUnframed {
                var_name,
                unframed_fact,
                origin_line: _,
            } => {
                let _ = (var_name, unframed_fact);
            }
            AdmissionReason::WeakInvariant { invariant_name, detail } => {
                let _ = (invariant_name, detail);
            }
            AdmissionReason::HiddenCalleeContract {
                callee_path,
                open_scope: _,
                contract_summary,
                allowed_output,
            } => {
                let _ = (callee_path, contract_summary, allowed_output);
            }
            AdmissionReason::UnboundedTerm { missing_bound } => {
                let _ = missing_bound;
            }
        }
    }
}

/// Falsifying state at a program point admitted by the local assumptions when no small concrete
/// run fails.
///
/// ALWAYS printed as `= state: at <program_point> (no run produced it): <bindings>` — NEVER as
/// `= run:`!
pub struct AdmittedStateCex {
    /// Human-readable program point (e.g. `"the head of the `for` loop"`).
    pub program_point: String,
    /// Rendered `(name, value)` bindings in the falsifying state (e.g. `("n", "2")`).
    pub bindings: Vec<(String, String)>,
    /// Explicit reasons explaining which invariant, unframed variable, or hidden callee admits it.
    pub admitted_by: Vec<AdmissionReason>,
}

impl Drop for AdmittedStateCex {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let AdmittedStateCex { program_point, bindings, admitted_by } = self;
        let _ = (program_point, bindings, admitted_by);
    }
}

/// Strict two-kind counterexample union.
///
/// Enforces by construction that a state no concrete `pcb/native` run produced can NEVER be
/// rendered as `= run:` or assigned `error[refuted]`.
pub enum Counterexample {
    /// Concrete failing execution from `pcb/native` `run_fun` (`= run:`, `error[refuted]`).
    ConcreteRun(ConcreteRunCex),
    /// Falsifying state admitted by weak annotations or hidden callees (`= state:`, `error[unproved]`).
    AdmittedState(AdmittedStateCex),
}

impl Drop for Counterexample {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            Counterexample::ConcreteRun(r) => {
                let _ = r;
            }
            Counterexample::AdmittedState(s) => {
                let _ = s;
            }
        }
    }
}

impl Counterexample {
    /// Returns `true` iff this counterexample was produced by an actual `pcb/native` execution.
    pub open(pub) fn is_concrete_run(&self) -> (concrete: bool)
        ensures concrete <==> match self {
            Counterexample::ConcreteRun(_) => true,
            Counterexample::AdmittedState(_) => false,
        }
    {
        match self {
            Counterexample::ConcreteRun(_) => true,
            Counterexample::AdmittedState(_) => false,
        }
    }

    /// Canonical rustc-layout field prefix (`"= run:"` for `ConcreteRun`, `"= state:"` for `AdmittedState`).
    pub open(pub) fn field_prefix(&self) -> (p: &'static str)
        ensures match self {
            Counterexample::ConcreteRun(_) => p == "= run:",
            Counterexample::AdmittedState(_) => p == "= state:",
        }
    {
        match self {
            Counterexample::ConcreteRun(_) => "= run:",
            Counterexample::AdmittedState(_) => "= state:",
        }
    }

    /// Canonical diagnostic code (`"refuted"` iff `ConcreteRun`, `"unproved"` iff `AdmittedState`).
    pub open(pub) fn diag_code(&self) -> (c: &'static str)
        ensures match self {
            Counterexample::ConcreteRun(_) => c == DIAG_CODE_REFUTED,
            Counterexample::AdmittedState(_) => c == DIAG_CODE_UNPROVED,
        }
    {
        match self {
            Counterexample::ConcreteRun(_) => DIAG_CODE_REFUTED,
            Counterexample::AdmittedState(_) => DIAG_CODE_UNPROVED,
        }
    }
}

// ---- Hidden-Callee Hints, Lemma/Rule-Set Suggestions & Machine Fix-Its ------------------------------

/// Hidden-callee disclosure printed as `= callee:` when a proof depends on an opaque function.
pub struct HiddenCalleeHint {
    /// Fully qualified path of the opaque callee.
    pub callee_path: String,
    /// Scope to which the callee's body is currently open (`Closed`, `Module`, `Crate`, `Pub`).
    pub current_scope: OpenScope,
    /// Rendered visible contract (`requires` / `ensures`) of the callee.
    pub contract_summary: String,
    /// Whether suggesting `[callee::body]` is legal (true ONLY inside a `law`, never a `fn` contract).
    pub suggest_body_hint: bool,
}

impl Drop for HiddenCalleeHint {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HiddenCalleeHint {
            callee_path,
            current_scope: _,
            contract_summary,
            suggest_body_hint: _,
        } = self;
        let _ = (callee_path, contract_summary);
    }
}

/// Actionable missing-lemma suggestion printed in `= help:`, naming both the lemma and the
/// `#![auto(..)]` rule-set module that supplies it.
pub struct LemmaSuggestion {
    /// Missing lemma path (e.g. `"std::spec::seq::seq_push_len"`).
    pub lemma_path: String,
    /// Rule-set module that provides it via `#![auto(..)]` (e.g. `"std::spec::seq"`).
    pub rule_set_mod: String,
    /// Brief explanation of why this lemma bridges the unproved step.
    pub reason: String,
}

impl Drop for LemmaSuggestion {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LemmaSuggestion { lemma_path, rule_set_mod, reason } = self;
        let _ = (lemma_path, rule_set_mod, reason);
    }
}

/// Machine-applicable source replacement attached to a diagnostic.
pub struct FixIt {
    /// Byte span in the source file to replace.
    pub span: SourceSpan,
    /// Canonical replacement text in Tactile syntax.
    pub replacement: String,
    /// Short human-readable description of the fix-it.
    pub message: String,
}

impl Drop for FixIt {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FixIt { span: _, replacement, message } = self;
        let _ = (replacement, message);
    }
}

// ---- Rich Rustc-Layout Diagnostic & Multi-Failure Batch ---------------------------------------------

/// Complete rustc-layout diagnostic record carrying all optional fields
/// (`= obligation:`, `= run:`/`= state:`, `= needs:`, `= knows:`, `= callee:`, `= cost:`, `= help:`).
pub struct RichDiagnostic {
    /// Core `door::types::DoorDiag` record (code, severity, primary message, span, obligation, help).
    pub core: DoorDiag,
    /// Workspace-relative file path printed on `--> path:line:col`.
    pub file_path: Option<String>,
    /// Optional source-code line snippet displayed under the gutter `| ...`.
    pub source_line: Option<String>,
    /// Optional two-kind counterexample (`ConcreteRun` or `AdmittedState`).
    pub counterexample: Option<Counterexample>,
    /// Optional `= needs:` formula delaborated into Tactile source syntax.
    pub needs: Option<String>,
    /// Optional `= knows:` explanatory lines (including framed hypotheses with source lines).
    pub knows: Vec<String>,
    /// Hidden callees named with their contracts (`= callee:`).
    pub callees: Vec<HiddenCalleeHint>,
    /// Optional `= cost:` note (deterministic steps spent or budget hit).
    pub cost_note: Option<String>,
    /// Suggested missing lemmas and `#![auto(..)]` rule sets (`= help:`).
    pub lemma_hints: Vec<LemmaSuggestion>,
    /// Machine-applicable fix-its (`= help:` + LSP quick-fix edits).
    pub fixits: Vec<FixIt>,
}

impl Drop for RichDiagnostic {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RichDiagnostic {
            core,
            file_path,
            source_line,
            counterexample,
            needs,
            knows,
            callees,
            cost_note,
            lemma_hints,
            fixits,
        } = self;
        let _ = (
            core,
            file_path,
            source_line,
            counterexample,
            needs,
            knows,
            callees,
            cost_note,
            lemma_hints,
            fixits,
        );
    }
}

/// Ghost invariant enforcing both (code/counterexample consistency: an `AdmittedState`
/// never carries `error[refuted]` and `ConcreteRun` always carries `error[refuted]`) and
/// the syntax rules (zero `#k` positional ordinals in any attached `ObLabel`).
pub open(pub) ghost fn rich_diag_wf(d: &RichDiagnostic) -> Prop {
    (match &d.core.obligation {
        Option::Some(lbl) => has_no_hash_ordinal(ob_label_text_spec(lbl)),
        Option::None => true,
    }) && (match &d.counterexample {
        Option::Some(Counterexample::ConcreteRun(_)) => {
            d.core.code.view() == DIAG_CODE_REFUTED.view()
        }
        Option::Some(Counterexample::AdmittedState(_)) => {
            d.core.code.view() == DIAG_CODE_UNPROVED.view()
        }
        Option::None => true,
    })
}

/// Multi-failure diagnostic accumulator ensuring every single failure in a compiler/prover run is
/// reported rather than stopping at the first error.
pub struct DiagBatch {
    /// All collected diagnostics in deterministic source-span / emission order.
    pub items: Vec<RichDiagnostic>,
    /// Count of `DiagSeverity::Error` diagnostics.
    pub error_count: usize,
    /// Count of `DiagSeverity::Warning` diagnostics.
    pub warning_count: usize,
    /// Count of `error[refuted]` diagnostics backed by concrete `pcb/native` runs.
    pub refuted_count: usize,
    /// Count of `error[unproved]` diagnostics.
    pub unproved_count: usize,
}

impl Drop for DiagBatch {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DiagBatch {
            items,
            error_count: _,
            warning_count: _,
            refuted_count: _,
            unproved_count: _,
        } = self;
        let _ = items;
    }
}

impl DiagBatch {
    /// Creates an empty `DiagBatch`.
    pub fn new() -> (b: DiagBatch)
        ensures b.items.len() == 0usize
            && b.error_count == 0usize
            && b.warning_count == 0usize
            && b.refuted_count == 0usize
            && b.unproved_count == 0usize
    {
        DiagBatch {
            items: Vec::new(),
            error_count: 0usize,
            warning_count: 0usize,
            refuted_count: 0usize,
            unproved_count: 0usize,
        }
    }

    /// Total number of recorded diagnostics across all severities.
    pub open(pub) fn len(&self) -> (n: usize)
        ensures n == self.items.len()
    {
        self.items.len()
    }

    /// Whether any `Error`-severity diagnostic has been recorded.
    pub open(pub) fn has_errors(&self) -> (e: bool)
        ensures e <==> (self.error_count > 0usize)
    {
        self.error_count > 0usize
    }

    /// Appends one `RichDiagnostic` to `self`, updating severity and `refuted`/`unproved` counters
    /// without discarding any earlier failures.
    pub fn push(&mut self, diag: RichDiagnostic) with Alloc
        requires self.error_count < usize::MAX
            && self.warning_count < usize::MAX
            && self.refuted_count < usize::MAX
            && self.unproved_count < usize::MAX
        requires rich_diag_wf(&diag)
        ensures self.items.len() == old(self).items.len() + 1usize
    {
        match diag.core.severity {
            DiagSeverity::Error => {
                self.error_count += 1usize;
                if diag.core.code.as_str() == DIAG_CODE_REFUTED {
                    self.refuted_count += 1usize;
                } else if diag.core.code.as_str() == DIAG_CODE_UNPROVED {
                    self.unproved_count += 1usize;
                }
            }
            DiagSeverity::Warning => {
                self.warning_count += 1usize;
            }
            DiagSeverity::Note | DiagSeverity::Help => {}
        }
        self.items.push(diag);
    }

    /// Wraps a plain `door::types::Diagnostic` (`DoorDiag`) and appends it to `self`.
    pub fn push_door_diag(
        &mut self,
        core: Diagnostic,
        file_path: Option<String>,
        source_line: Option<String>,
    ) with Alloc
        requires self.error_count < usize::MAX
            && self.warning_count < usize::MAX
            && self.refuted_count < usize::MAX
            && self.unproved_count < usize::MAX
        requires match &core.obligation {
            Option::Some(lbl) => has_no_hash_ordinal(ob_label_text_spec(lbl)),
            Option::None => true,
        }
        ensures self.items.len() == old(self).items.len() + 1usize
    {
        let rich = RichDiagnostic {
            core,
            file_path,
            source_line,
            counterexample: Option::None,
            needs: Option::None,
            knows: Vec::new(),
            callees: Vec::new(),
            cost_note: Option::None,
            lemma_hints: Vec::new(),
            fixits: Vec::new(),
        };
        self.push(rich);
    }
}

// ---- Smart Constructors & Renderer Options ----------------------------------------------------------

/// Helper formatting an `OpenScope` for diagnostic text and JSON output.
fn open_scope_label(scope: OpenScope) -> &'static str {
    match scope {
        OpenScope::Closed => "closed",
        OpenScope::Module => "open(mod)",
        OpenScope::Crate => "open(crate)",
        OpenScope::Pub => "open(pub)",
    }
}

/// Maps a 4-bit nibble (`0..=15`) to its lowercase hexadecimal ASCII `char`.
fn hex_nibble_char(nibble: u8) -> char {
    match nibble & 0x0fu8 {
        0u8 => '0',
        1u8 => '1',
        2u8 => '2',
        3u8 => '3',
        4u8 => '4',
        5u8 => '5',
        6u8 => '6',
        7u8 => '7',
        8u8 => '8',
        9u8 => '9',
        10u8 => 'a',
        11u8 => 'b',
        12u8 => 'c',
        13u8 => 'd',
        14u8 => 'e',
        _ => 'f',
    }
}

/// Writes `s` as a double-quoted RFC 8259 JSON string into `out`.
fn write_json_str<W: Write>(s: &str, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    out.write_char('"')?;
    let bytes = s.as_bytes();
    let mut chunk_start = 0usize;
    for i in 0usize..bytes.len() {
        let b = bytes[i];
        let needs_escape = b == b'"' || b == b'\\' || b < 0x20u8;
        if needs_escape {
            if chunk_start < i && s.is_char_boundary(chunk_start) && s.is_char_boundary(i) {
                out.write_str(s.sub_slice(chunk_start, i))?;
            }
            if b == b'"' {
                out.write_str("\\\"")?;
            } else if b == b'\\' {
                out.write_str("\\\\")?;
            } else if b == b'\n' {
                out.write_str("\\n")?;
            } else if b == b'\r' {
                out.write_str("\\r")?;
            } else if b == b'\t' {
                out.write_str("\\t")?;
            } else {
                out.write_str("\\u00")?;
                out.write_char(hex_nibble_char(b >> 4u8))?;
                out.write_char(hex_nibble_char(b & 0x0fu8))?;
            }
            chunk_start = i + 1usize;
        }
    }
    if chunk_start < bytes.len() && s.is_char_boundary(chunk_start) {
        out.write_str(s.sub_slice(chunk_start, bytes.len()))?;
    }
    out.write_char('"')
}

/// Constructs an `error[refuted]` `RichDiagnostic` backed by a concrete `pcb/native` run.
pub fn make_refuted_diag(
    message: String,
    file_path: String,
    span: SourceSpan,
    obligation: ObLabel,
    cex: ConcreteRunCex,
    help: Option<String>,
) -> (d: RichDiagnostic) with Alloc
    requires has_no_hash_ordinal(ob_label_text_spec(&obligation))
    ensures rich_diag_wf(&d)
        && d.core.severity == DiagSeverity::Error
        && d.core.code.view() == DIAG_CODE_REFUTED.view()
{
    let core = DoorDiag {
        code: String::from_str(DIAG_CODE_REFUTED),
        severity: DiagSeverity::Error,
        message,
        span: Option::Some(span),
        obligation: Option::Some(obligation),
        help,
    };
    RichDiagnostic {
        core,
        file_path: Option::Some(file_path),
        source_line: Option::None,
        counterexample: Option::Some(Counterexample::ConcreteRun(cex)),
        needs: Option::None,
        knows: Vec::new(),
        callees: Vec::new(),
        cost_note: Option::None,
        lemma_hints: Vec::new(),
        fixits: Vec::new(),
    }
}

/// Constructs an `error[unproved]` `RichDiagnostic` carrying an optional `AdmittedStateCex`
/// (always labelled `(no run produced it)`), `= needs:`, `= knows:`, hidden callees, and lemma hints.
pub fn make_unproved_diag(
    message: String,
    file_path: String,
    span: SourceSpan,
    obligation: ObLabel,
    admitted_state: Option<AdmittedStateCex>,
    needs: Option<String>,
    knows: Vec<String>,
    callees: Vec<HiddenCalleeHint>,
    lemma_hints: Vec<LemmaSuggestion>,
    steps_spent: Option<u64>,
) -> (d: RichDiagnostic) with Alloc
    requires has_no_hash_ordinal(ob_label_text_spec(&obligation))
    ensures rich_diag_wf(&d)
        && d.core.severity == DiagSeverity::Error
        && d.core.code.view() == DIAG_CODE_UNPROVED.view()
{
    let counterexample = match admitted_state {
        Option::Some(st) => Option::Some(Counterexample::AdmittedState(st)),
        Option::None => Option::None,
    };
    let cost_note = match steps_spent {
        Option::Some(steps) => {
            let mut note = String::new();
            let _ = Display::fmt(&steps, &mut note);
            note.push_str(" steps spent");
            Option::Some(note)
        }
        Option::None => Option::None,
    };
    let core = DoorDiag {
        code: String::from_str(DIAG_CODE_UNPROVED),
        severity: DiagSeverity::Error,
        message,
        span: Option::Some(span),
        obligation: Option::Some(obligation),
        help: Option::None,
    };
    RichDiagnostic {
        core,
        file_path: Option::Some(file_path),
        source_line: Option::None,
        counterexample,
        needs,
        knows,
        callees,
        cost_note,
        lemma_hints,
        fixits: Vec::new(),
    }
}

/// Constructs a check-time `RichDiagnostic` for a `FrontDiagCode` with optional machine fix-its.
pub fn make_check_diag(
    code: FrontDiagCode,
    severity: DiagSeverity,
    message: String,
    file_path: String,
    span: SourceSpan,
    fixits: Vec<FixIt>,
) -> (d: RichDiagnostic) with Alloc
    ensures rich_diag_wf(&d) && d.core.severity == severity
{
    let core = DoorDiag {
        code: String::from_str(front_diag_code_str(code)),
        severity,
        message,
        span: Option::Some(span),
        obligation: Option::None,
        help: Option::None,
    };
    RichDiagnostic {
        core,
        file_path: Option::Some(file_path),
        source_line: Option::None,
        counterexample: Option::None,
        needs: Option::None,
        knows: Vec::new(),
        callees: Vec::new(),
        cost_note: Option::None,
        lemma_hints: Vec::new(),
        fixits,
    }
}

/// Delaborates an unproved kernel goal term into the single-line Tactile syntax used for `= needs:`
/// (`compiler::model::delab`).
pub fn format_diag_goal_term(
    env: &Env,
    arena: &TermArena,
    term: TermId,
) -> (text: String) with Alloc
    requires arena.has_term(term)
    ensures true
{
    let cfg = DelabCfg::for_diagnostic();
    delab_term_to_string(env, arena, cfg, term)
}

/// Configuration controlling rustc-layout text and JSON diagnostic rendering.
pub struct DiagRenderOpts {
    /// Emit ANSI terminal color escapes (disabled by default for deterministic ASCII snapshots).
    pub color: bool,
    /// Emit machine-readable JSON lines (`--json`) instead of human rustc-layout text.
    pub json: bool,
    /// Include the `|` source-snippet line when available (default `true`).
    pub show_source_lines: bool,
    /// Optional cap on printed diagnostics (`Option::None` reports ALL failures).
    pub max_printed: Option<usize>,
}

impl Copy for DiagRenderOpts {
    open(pub) fn copy(&self) -> (r: DiagRenderOpts)
        ensures r == *self
    {
        DiagRenderOpts {
            color: self.color,
            json: self.json,
            show_source_lines: self.show_source_lines,
            max_printed: self.max_printed,
        }
    }
}

impl Clone for DiagRenderOpts {
    open(pub) fn clone(&self) -> (c: DiagRenderOpts)
        ensures c == *self
    {
        self.copy()
    }
}

impl DiagRenderOpts {
    /// Canonical deterministic ASCII terminal rendering reporting ALL failures.
    pub open(pub) fn standard() -> (opts: DiagRenderOpts)
        ensures !opts.color && !opts.json && opts.show_source_lines && opts.max_printed.is_none()
    {
        DiagRenderOpts {
            color: false,
            json: false,
            show_source_lines: true,
            max_printed: Option::None,
        }
    }

    /// Machine-readable JSON rendering (`--json`).
    pub open(pub) fn json_output() -> (opts: DiagRenderOpts)
        ensures !opts.color && opts.json && opts.max_printed.is_none()
    {
        DiagRenderOpts {
            color: false,
            json: true,
            show_source_lines: true,
            max_printed: Option::None,
        }
    }
}

/// Renders one `RichDiagnostic` in rustc layout (`error[<code>]: <msg>`, `--> path:line:col`,
/// `= obligation:`, `= run:` or `= state: .. (no run produced it)`, `= needs:`, `= knows:`,
/// `= callee:`, `= cost:`, `= help:`) into `out`.
pub fn render_rich_diagnostic<W: Write>(
    diag: &RichDiagnostic,
    opts: &DiagRenderOpts,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires rich_diag_wf(diag)
    ensures true
{
    // 1. Header line: `<severity>[<code>]: <message>`
    let sev_str = severity_prefix(diag.core.severity.copy());
    if opts.color {
        match diag.core.severity {
            DiagSeverity::Error => out.write_str("\x1b[1;31m")?,
            DiagSeverity::Warning => out.write_str("\x1b[1;33m")?,
            DiagSeverity::Note => out.write_str("\x1b[1;36m")?,
            DiagSeverity::Help => out.write_str("\x1b[1;32m")?,
        }
    }
    out.write_str(sev_str)?;
    if !diag.core.code.is_empty() {
        out.write_char('[')?;
        out.write_str(diag.core.code.as_str())?;
        out.write_char(']')?;
    }
    if opts.color {
        out.write_str("\x1b[0m")?;
    }
    out.write_str(": ")?;
    out.write_str(diag.core.message.as_str())?;
    out.write_char('\n')?;

    // 2. Source location line: `  --> <path>:<line>:<col>`
    match diag.core.span {
        Option::Some(sp) => {
            out.write_str("  --> ")?;
            match &diag.file_path {
                Option::Some(p) => out.write_str(p.as_str())?,
                Option::None => {
                    let hex = sp.file.to_hex_string();
                    out.write_str(hex.sub_slice(0usize, 12usize))?;
                }
            }
            out.write_char(':')?;
            Display::fmt(&sp.line, out)?;
            out.write_char(':')?;
            Display::fmt(&sp.col, out)?;
            out.write_char('\n')?;

            // 3. Optional source line snippet + caret underline
            if opts.show_source_lines {
                match &diag.source_line {
                    Option::Some(src_line) => {
                        out.write_str("   |\n")?;
                        out.write_char(' ')?;
                        Display::fmt(&sp.line, out)?;
                        out.write_str(" | ")?;
                        out.write_str(src_line.as_str())?;
                        out.write_char('\n')?;
                        out.write_str("   | ")?;
                        let pad: u32 = if sp.col > 1u32 { sp.col - 1u32 } else { 0u32 };
                        for _ in 0u32..pad {
                            out.write_char(' ')?;
                        }
                        let carets: u32 = if sp.len > 0u32 { sp.len } else { 1u32 };
                        for _ in 0u32..carets {
                            out.write_char('^')?;
                        }
                        out.write_char('\n')?;
                    }
                    Option::None => {}
                }
            }
        }
        Option::None => {}
    }

    // 4. Obligation label (`= obligation: <ObLabel>`, zero `#k` ordinals)
    match &diag.core.obligation {
        Option::Some(lbl) => {
            out.write_str("   = obligation: ")?;
            lbl.format_label(out)?;
            out.write_char('\n')?;
        }
        Option::None => {}
    }

    // 5. Two-kind counterexample (`= run:` vs `= state: .. (no run produced it)`)
    match &diag.counterexample {
        Option::Some(Counterexample::ConcreteRun(run_cex)) => {
            out.write_str("   = run: ")?;
            out.write_str(run_cex.fn_name.as_str())?;
            out.write_char('(')?;
            out.write_str(run_cex.input_args.as_str())?;
            out.write_str(") returns ")?;
            out.write_str(run_cex.actual_output.as_str())?;
            out.write_str(", and ")?;
            out.write_str(run_cex.violated_clause.as_str())?;
            out.write_char('\n')?;
            match &run_cex.branch_explanation {
                Option::Some(expl) => {
                    out.write_str("   = note: ")?;
                    out.write_str(expl.as_str())?;
                    out.write_char('\n')?;
                }
                Option::None => {}
            }
        }
        Option::Some(Counterexample::AdmittedState(st_cex)) => {
            out.write_str("   = state: at ")?;
            out.write_str(st_cex.program_point.as_str())?;
            out.write_str(" (no run produced it): ")?;
            for bi in 0usize..st_cex.bindings.len() {
                if bi > 0usize {
                    out.write_str(", ")?;
                }
                out.write_str(st_cex.bindings[bi].0.as_str())?;
                out.write_str(" = ")?;
                out.write_str(st_cex.bindings[bi].1.as_str())?;
            }
            out.write_char('\n')?;
            for ri in 0usize..st_cex.admitted_by.len() {
                match &st_cex.admitted_by[ri] {
                    AdmissionReason::LoopHeadUnframed {
                        var_name,
                        unframed_fact,
                        origin_line,
                    } => {
                        out.write_str("   = note: `")?;
                        out.write_str(var_name.as_str())?;
                        out.write_str("` changes in the loop, so `")?;
                        out.write_str(unframed_fact.as_str())?;
                        out.write_char('`')?;
                        match origin_line {
                            Option::Some(ln) => {
                                out.write_str(" (line ")?;
                                Display::fmt(ln, out)?;
                                out.write_char(')')?;
                            }
                            Option::None => {}
                        }
                        out.write_str(" is not framed\n")?;
                    }
                    AdmissionReason::WeakInvariant { invariant_name, detail } => {
                        out.write_str("   = note: invariant `")?;
                        out.write_str(invariant_name.as_str())?;
                        out.write_str("` admits this state: ")?;
                        out.write_str(detail.as_str())?;
                        out.write_char('\n')?;
                    }
                    AdmissionReason::HiddenCalleeContract {
                        callee_path,
                        open_scope,
                        contract_summary,
                        allowed_output,
                    } => {
                        out.write_str("   = note: callee `")?;
                        out.write_str(callee_path.as_str())?;
                        out.write_str("` (")?;
                        out.write_str(open_scope_label(open_scope.copy()))?;
                        out.write_str(") contract (")?;
                        out.write_str(contract_summary.as_str())?;
                        out.write_str(") allows returning ")?;
                        out.write_str(allowed_output.as_str())?;
                        out.write_char('\n')?;
                    }
                    AdmissionReason::UnboundedTerm { missing_bound } => {
                        out.write_str("   = note: missing bound: ")?;
                        out.write_str(missing_bound.as_str())?;
                        out.write_char('\n')?;
                    }
                }
            }
        }
        Option::None => {}
    }

    // 6. `= needs:`
    match &diag.needs {
        Option::Some(needs) => {
            out.write_str("   = needs: ")?;
            out.write_str(needs.as_str())?;
            out.write_char('\n')?;
        }
        Option::None => {}
    }

    // 7. `= knows:`
    for ki in 0usize..diag.knows.len() {
        out.write_str("   = knows: ")?;
        out.write_str(diag.knows[ki].as_str())?;
        out.write_char('\n')?;
    }

    // 8. `= callee:`
    for ci in 0usize..diag.callees.len() {
        let c = &diag.callees[ci];
        out.write_str("   = callee: ")?;
        out.write_str(c.callee_path.as_str())?;
        out.write_str(" (")?;
        out.write_str(open_scope_label(c.current_scope.copy()))?;
        out.write_str("): ")?;
        out.write_str(c.contract_summary.as_str())?;
        out.write_char('\n')?;
        if c.suggest_body_hint {
            out.write_str("   = help: add `[")?;
            out.write_str(c.callee_path.as_str())?;
            out.write_str("::body]` to unfold its closed body inside this law\n")?;
        }
    }

    // 9. `= cost:`
    match &diag.cost_note {
        Option::Some(cn) => {
            out.write_str("   = cost: ")?;
            out.write_str(cn.as_str())?;
            out.write_char('\n')?;
        }
        Option::None => {}
    }

    // 10. `= help:` from lemma suggestions, fix-its, and core help
    for li in 0usize..diag.lemma_hints.len() {
        let lh = &diag.lemma_hints[li];
        out.write_str("   = help: consider `")?;
        out.write_str(lh.lemma_path.as_str())?;
        out.write_str("` (from `#![auto(")?;
        out.write_str(lh.rule_set_mod.as_str())?;
        out.write_str(")]`): ")?;
        out.write_str(lh.reason.as_str())?;
        out.write_char('\n')?;
    }
    for fi in 0usize..diag.fixits.len() {
        let fx = &diag.fixits[fi];
        out.write_str("   = help: ")?;
        out.write_str(fx.message.as_str())?;
        out.write_str(": replace with `")?;
        out.write_str(fx.replacement.as_str())?;
        out.write_str("`\n")?;
    }
    match &diag.core.help {
        Option::Some(h) => {
            out.write_str("   = help: ")?;
            out.write_str(h.as_str())?;
            out.write_char('\n')?;
        }
        Option::None => {}
    }

    Result::Ok(())
}

/// Renders ALL diagnostics in `batch` in deterministic location order into `out`, followed by a
/// concise summary count of errors, warnings, refuted obligations, and unproved obligations.
pub fn render_diag_batch<W: Write>(
    batch: &DiagBatch,
    opts: &DiagRenderOpts,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires forall i in 0usize..batch.items.len() { rich_diag_wf(&batch.items[i]) }
    ensures true
{
    if opts.json {
        return render_diag_batch_json(batch, out);
    }
    let total = batch.items.len();
    let limit = match opts.max_printed {
        Option::Some(cap) => {
            if cap < total {
                cap
            } else {
                total
            }
        }
        Option::None => total,
    };
    for i in 0usize..limit {
        if i > 0usize {
            out.write_char('\n')?;
        }
        render_rich_diagnostic(&batch.items[i], opts, out)?;
    }
    if limit < total {
        out.write_str("... (")?;
        let omitted = total - limit;
        Display::fmt(&omitted, out)?;
        out.write_str(" more diagnostics omitted)\n")?;
    }
    if total > 0usize {
        out.write_str("summary: ")?;
        Display::fmt(&batch.error_count, out)?;
        out.write_str(" error(s) (")?;
        Display::fmt(&batch.refuted_count, out)?;
        out.write_str(" refuted, ")?;
        Display::fmt(&batch.unproved_count, out)?;
        out.write_str(" unproved), ")?;
        Display::fmt(&batch.warning_count, out)?;
        out.write_str(" warning(s)\n")?;
    }
    Result::Ok(())
}

/// Renders `batch` as deterministic RFC 8259 JSON records (for `--json` and LSP ingestion).
pub fn render_diag_batch_json<W: Write>(
    batch: &DiagBatch,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires forall i in 0usize..batch.items.len() { rich_diag_wf(&batch.items[i]) }
    ensures true
{
    out.write_str("{\"diagnostics\":[")?;
    for i in 0usize..batch.items.len() {
        if i > 0usize {
            out.write_char(',')?;
        }
        let d = &batch.items[i];
        out.write_str("{\"severity\":")?;
        write_json_str(severity_prefix(d.core.severity.copy()), out)?;
        out.write_str(",\"code\":")?;
        write_json_str(d.core.code.as_str(), out)?;
        out.write_str(",\"message\":")?;
        write_json_str(d.core.message.as_str(), out)?;

        out.write_str(",\"file\":")?;
        match &d.file_path {
            Option::Some(p) => write_json_str(p.as_str(), out)?,
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"span\":")?;
        match d.core.span {
            Option::Some(sp) => {
                out.write_str("{\"line\":")?;
                Display::fmt(&sp.line, out)?;
                out.write_str(",\"col\":")?;
                Display::fmt(&sp.col, out)?;
                out.write_str(",\"len\":")?;
                Display::fmt(&sp.len, out)?;
                out.write_char('}')?;
            }
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"obligation\":")?;
        match &d.core.obligation {
            Option::Some(lbl) => {
                let mut lbl_str = String::new();
                let _ = lbl.format_label(&mut lbl_str);
                write_json_str(lbl_str.as_str(), out)?;
            }
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"counterexample\":")?;
        match &d.counterexample {
            Option::Some(Counterexample::ConcreteRun(r)) => {
                out.write_str("{\"kind\":\"run\",\"fn\":")?;
                write_json_str(r.fn_name.as_str(), out)?;
                out.write_str(",\"input_args\":")?;
                write_json_str(r.input_args.as_str(), out)?;
                out.write_str(",\"actual_output\":")?;
                write_json_str(r.actual_output.as_str(), out)?;
                out.write_str(",\"violated_clause\":")?;
                write_json_str(r.violated_clause.as_str(), out)?;
                out.write_char('}')?;
            }
            Option::Some(Counterexample::AdmittedState(s)) => {
                out.write_str("{\"kind\":\"state\",\"no_run_produced_it\":true,\"program_point\":")?;
                write_json_str(s.program_point.as_str(), out)?;
                out.write_str(",\"bindings\":[")?;
                for bi in 0usize..s.bindings.len() {
                    if bi > 0usize {
                        out.write_char(',')?;
                    }
                    out.write_str("{\"name\":")?;
                    write_json_str(s.bindings[bi].0.as_str(), out)?;
                    out.write_str(",\"value\":")?;
                    write_json_str(s.bindings[bi].1.as_str(), out)?;
                    out.write_char('}')?;
                }
                out.write_str("]}")?;
            }
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"needs\":")?;
        match &d.needs {
            Option::Some(n) => write_json_str(n.as_str(), out)?,
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"knows\":[")?;
        for ki in 0usize..d.knows.len() {
            if ki > 0usize {
                out.write_char(',')?;
            }
            write_json_str(d.knows[ki].as_str(), out)?;
        }
        out.write_char(']')?;

        out.write_str(",\"callees\":[")?;
        for ci in 0usize..d.callees.len() {
            if ci > 0usize {
                out.write_char(',')?;
            }
            let c = &d.callees[ci];
            out.write_str("{\"path\":")?;
            write_json_str(c.callee_path.as_str(), out)?;
            out.write_str(",\"scope\":")?;
            write_json_str(open_scope_label(c.current_scope.copy()), out)?;
            out.write_str(",\"contract\":")?;
            write_json_str(c.contract_summary.as_str(), out)?;
            out.write_str(",\"suggest_body_hint\":")?;
            if c.suggest_body_hint {
                out.write_str("true")?;
            } else {
                out.write_str("false")?;
            }
            out.write_char('}')?;
        }
        out.write_char(']')?;

        out.write_str(",\"cost\":")?;
        match &d.cost_note {
            Option::Some(cn) => write_json_str(cn.as_str(), out)?,
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"help\":")?;
        match &d.core.help {
            Option::Some(h) => write_json_str(h.as_str(), out)?,
            Option::None => out.write_str("null")?,
        }

        out.write_str(",\"fixits\":[")?;
        for fi in 0usize..d.fixits.len() {
            if fi > 0usize {
                out.write_char(',')?;
            }
            let fx = &d.fixits[fi];
            out.write_str("{\"line\":")?;
            Display::fmt(&fx.span.line, out)?;
            out.write_str(",\"col\":")?;
            Display::fmt(&fx.span.col, out)?;
            out.write_str(",\"len\":")?;
            Display::fmt(&fx.span.len, out)?;
            out.write_str(",\"replacement\":")?;
            write_json_str(fx.replacement.as_str(), out)?;
            out.write_str(",\"message\":")?;
            write_json_str(fx.message.as_str(), out)?;
            out.write_char('}')?;
        }
        out.write_str("]}")?;
    }
    out.write_str("],\"summary\":{\"total\":")?;
    let total = batch.items.len();
    Display::fmt(&total, out)?;
    out.write_str(",\"errors\":")?;
    Display::fmt(&batch.error_count, out)?;
    out.write_str(",\"warnings\":")?;
    Display::fmt(&batch.warning_count, out)?;
    out.write_str(",\"refuted\":")?;
    Display::fmt(&batch.refuted_count, out)?;
    out.write_str(",\"unproved\":")?;
    Display::fmt(&batch.unproved_count, out)?;
    out.write_str("}}\n")
}

/// Convenience wrapper rendering a `DiagBatch` into a freshly allocated `String`.
pub fn diag_batch_to_string(
    batch: &DiagBatch,
    opts: &DiagRenderOpts,
) -> (text: String) with Alloc
    requires forall i in 0usize..batch.items.len() { rich_diag_wf(&batch.items[i]) }
    ensures true
{
    let mut text = String::new();
    let _ = render_diag_batch(batch, opts, &mut text);
    text
}

// ---- Counterexample & Diagnostic Invariant Laws ---------------------------------------

/// An `AdmittedState` counterexample is NEVER reported as a concrete `= run:` and ALWAYS maps to
/// `error[unproved]`, whereas `ConcreteRun` maps strictly to `= run:` and `error[refuted]`.
#[simp]
pub law cex_two_kinds_never_conflated(cex: Counterexample)
    ensures cex.is_concrete_run() ==> (cex.field_prefix() == "= run:" && cex.diag_code() == DIAG_CODE_REFUTED)
    ensures !cex.is_concrete_run() ==> (cex.field_prefix() == "= state:" && cex.diag_code() == DIAG_CODE_UNPROVED)
    by crush([
        Counterexample::is_concrete_run,
        Counterexample::field_prefix,
        Counterexample::diag_code,
    ]);

/// Standard diagnostic options report every failure without truncation.
#[simp]
pub law standard_diag_opts_unbounded()
    ensures DiagRenderOpts::standard().max_printed.is_none()
        && !DiagRenderOpts::standard().color
    by crush([DiagRenderOpts::standard]);

/// Check-time `FrontDiagCode` strings are always non-empty kebab-case identifiers.
#[simp]
pub law front_diag_code_nonempty(code: FrontDiagCode)
    ensures !front_diag_code_str(code).is_empty()
    by crush([front_diag_code_str, FrontDiagCode::as_str]);
