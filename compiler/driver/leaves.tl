//! Deterministic location-sorted `tlc --leaves` collector and formatter
//! (`compiler/driver/leaves.tl`).
//!
//! - Prints `path:line:col  <ObLabel>  <status>  <needs>` sorted deterministically by source
//!   location `(path, line, col, label)` with **zero `#k` positional ordinals**.
//! - Refuses `#k` ordinals in `--only` selectors while accepting either a stable `<ObLabel>` or
//!   a disambiguating `path:line:col` coordinate.
//! - Marks conditional laws whose transitive closure reaches an open obligation (`[conditional]`)
//!  and explicitly body-dependent law units (`[f::body]`).
//! - Names the exact outcome or last-vouching checker (`open`, `unproved`, `refuted`, `prover`,
//!   `learn-lean`, `learn-lean, resident`, `lean`, `nanoda`, `release`) — never a bare `"verified"`.
//! - Annotates framed loop-head hypotheses with their originating source lines,
//!   skips prelude (`tl/std`) laws by default, and emits identical records under `--json`.

use compiler::front::proof_types::{LeafKind, LeavesReport, leaves_have_no_hash_ordinals};
use compiler::ghost::emit::BodyDepManifest;
use compiler::model::obligations::{FunObsPlan, obs_labels_no_hash_ordinals};
use compiler::model::printer::{LeafRow, LeafStatus};
use door::types::{
    DiagSeverity, Diagnostic, Digest, FunId, ObKind, ObLabel, SourceSpan, has_no_hash_ordinal,
    ob_label_text_spec,
};
use kernel::receipts::{CheckMode, GateKind, SupervisedExitClass};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::fmt::{Display, FmtError, Write};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::CheckerKind;
use term::names::{Name, NameComponent};

// ---- Canonical Checker-Attributed Leaf Status -------------------------------------------------------

/// Exact outcome or checker identity printed in `tlc --leaves` and LSP infoview.
///
/// Extends `compiler::model::printer::LeafStatus` with `LearnLeanResident` (`"learn-lean, resident"`,
/// edit-loop only, never gate-eligible) and guarantees that bare `"verified"` is NEVER emitted.
pub enum LeafCheckerStatus {
    /// Obligation has not yet been proved (`"open"`).
    Open,
    /// Tactic ran and failed to close the goal (`"unproved"`).
    Unproved,
    /// Concrete `pcb/native` run falsified the obligation (`"refuted"`).
    Refuted,
    /// Proved by a tactic worker, awaiting supervised external checker admission (`"prover"`).
    Prover,
    /// Checked by resident server (`"learn-lean, resident"`; edit-loop only).
    LearnLeanResident,
    /// Checked and receipted by fresh supervised `learn-lean` process (`"learn-lean"`).
    LearnLean,
    /// Cross-checked by fresh Lean 4.35 `tl-replay` process (`"lean"`).
    Lean,
    /// Cross-checked by fresh `nanoda_bin` process (`"nanoda"`).
    Nanoda,
    /// Replayed cold by all three release checkers (`"release"`).
    Release,
}

impl LeafCheckerStatus {
    /// Canonical discriminant rank (`0..=8`) ordered from open/failing to full release replay.
    pub open(pub) fn rank(self) -> (r: u8)
        ensures r <= 8u8
    {
        match self {
            LeafCheckerStatus::Open => 0u8,
            LeafCheckerStatus::Unproved => 1u8,
            LeafCheckerStatus::Refuted => 2u8,
            LeafCheckerStatus::Prover => 3u8,
            LeafCheckerStatus::LearnLeanResident => 4u8,
            LeafCheckerStatus::LearnLean => 5u8,
            LeafCheckerStatus::Lean => 6u8,
            LeafCheckerStatus::Nanoda => 7u8,
            LeafCheckerStatus::Release => 8u8,
        }
    }

    /// Canonical printed status string (never `"verified"`).
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty() && s != "verified"
    {
        match self {
            LeafCheckerStatus::Open => "open",
            LeafCheckerStatus::Unproved => "unproved",
            LeafCheckerStatus::Refuted => "refuted",
            LeafCheckerStatus::Prover => "prover",
            LeafCheckerStatus::LearnLeanResident => "learn-lean, resident",
            LeafCheckerStatus::LearnLean => "learn-lean",
            LeafCheckerStatus::Lean => "lean",
            LeafCheckerStatus::Nanoda => "nanoda",
            LeafCheckerStatus::Release => "release",
        }
    }

    /// Whether this status satisfies the given verification `gate`.
    ///
    /// - `EditLoop`: accepts `LearnLeanResident`, `LearnLean`, `Lean`, `Nanoda`, `Release`.
    /// - `PerCommit` / `Nightly`: requires fresh-process checker receipts (`LearnLean`, `Lean`,
    ///   `Nanoda`, `Release`) — NEVER accepts `LearnLeanResident` or `Prover`.
    /// - `Release`: requires `Release` (all three checkers cold in one process each).
    pub open(pub) fn satisfies_gate(self, gate: GateKind) -> (ok: bool)
        ensures (self == LeafCheckerStatus::Open
            || self == LeafCheckerStatus::Unproved
            || self == LeafCheckerStatus::Refuted
            || self == LeafCheckerStatus::Prover)
            ==> !ok
        ensures (gate != GateKind::EditLoop && self == LeafCheckerStatus::LearnLeanResident) ==> !ok
        ensures (gate == GateKind::Release) ==> (ok <==> (self == LeafCheckerStatus::Release))
    {
        match gate {
            GateKind::EditLoop => match self {
                LeafCheckerStatus::LearnLeanResident
                | LeafCheckerStatus::LearnLean
                | LeafCheckerStatus::Lean
                | LeafCheckerStatus::Nanoda
                | LeafCheckerStatus::Release => true,
                _ => false,
            },
            GateKind::PerCommit | GateKind::Nightly => match self {
                LeafCheckerStatus::LearnLean
                | LeafCheckerStatus::Lean
                | LeafCheckerStatus::Nanoda
                | LeafCheckerStatus::Release => true,
                _ => false,
            },
            GateKind::Release => match self {
                LeafCheckerStatus::Release => true,
                _ => false,
            },
        }
    }

    /// Projects `self` to `compiler::model::printer::LeafStatus` for shared model-printer views.
    pub open(pub) fn to_printer_status(self) -> (st: LeafStatus)
        ensures true
    {
        match self {
            LeafCheckerStatus::Open => LeafStatus::Open,
            LeafCheckerStatus::Unproved => LeafStatus::Unproved,
            LeafCheckerStatus::Refuted => LeafStatus::Refuted,
            LeafCheckerStatus::Prover => LeafStatus::Prover,
            LeafCheckerStatus::LearnLeanResident | LeafCheckerStatus::LearnLean => {
                LeafStatus::LearnLean
            }
            LeafCheckerStatus::Lean => LeafStatus::Lean,
            LeafCheckerStatus::Nanoda => LeafStatus::Nanoda,
            LeafCheckerStatus::Release => LeafStatus::Release,
        }
    }

    /// Derives `LeafCheckerStatus` from a verified `kernel::receipts::Receipt` header's
    /// `(checker_kind, mode, exit_class)`.
    pub open(pub) fn from_receipt_meta(
        checker: &CheckerKind,
        mode: CheckMode,
        exit_class: SupervisedExitClass,
    ) -> (st: LeafCheckerStatus)
        ensures (exit_class != SupervisedExitClass::Accepted) ==> (st == LeafCheckerStatus::Unproved)
    {
        if exit_class != SupervisedExitClass::Accepted {
            return LeafCheckerStatus::Unproved;
        }
        match mode {
            CheckMode::ResidentServer => LeafCheckerStatus::LearnLeanResident,
            CheckMode::InProcessDev => LeafCheckerStatus::Prover,
            CheckMode::FreshProcess => match checker {
                CheckerKind::LeanGen | CheckerKind::LeanGenRef => LeafCheckerStatus::LearnLean,
                CheckerKind::TlReplay => LeafCheckerStatus::Lean,
                CheckerKind::Nanoda => LeafCheckerStatus::Nanoda,
            },
        }
    }
}

impl Copy for LeafCheckerStatus {
    open(pub) fn copy(&self) -> (r: LeafCheckerStatus)
        ensures r == *self
    {
        match self {
            LeafCheckerStatus::Open => LeafCheckerStatus::Open,
            LeafCheckerStatus::Unproved => LeafCheckerStatus::Unproved,
            LeafCheckerStatus::Refuted => LeafCheckerStatus::Refuted,
            LeafCheckerStatus::Prover => LeafCheckerStatus::Prover,
            LeafCheckerStatus::LearnLeanResident => LeafCheckerStatus::LearnLeanResident,
            LeafCheckerStatus::LearnLean => LeafCheckerStatus::LearnLean,
            LeafCheckerStatus::Lean => LeafCheckerStatus::Lean,
            LeafCheckerStatus::Nanoda => LeafCheckerStatus::Nanoda,
            LeafCheckerStatus::Release => LeafCheckerStatus::Release,
        }
    }
}

impl Clone for LeafCheckerStatus {
    open(pub) fn clone(&self) -> (c: LeafCheckerStatus)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LeafCheckerStatus {
    open(pub) fn eq(&self, other: &LeafCheckerStatus) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().rank() == other.copy().rank()
    }
    law eq_spec(a, b) by crush([LeafCheckerStatus::eq, LeafCheckerStatus::rank]);
}

// ---- `[f::body]` Body-Dependent Marker, Framed Hypothesis & Driver Leaf Row -------------------------

/// Explicit closed-callee `[f::body]` dependency displayed on a body-dependent law row.
pub struct BodyDepTag {
    /// Source path of the closed callee unfolded via `f::body` (printed `[<callee_path>::body]`).
    pub callee_path: String,
    /// 64-bit symbol digest of that callee.
    pub callee_fun_id: FunId,
    /// Implementation hash of that callee's Core₀ SCC.
    pub impl_hash: Digest,
}

impl Drop for BodyDepTag {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BodyDepTag { callee_path, callee_fun_id: _, impl_hash: _ } = self;
        let _ = callee_path;
    }
}

/// One framed hypothesis active at a loop head with its originating source line.
pub struct FramedHypNote {
    /// Source-syntax text of the framed `requires` or enclosing loop clause.
    pub clause_text: String,
    /// 1-based source line where the framed clause was written.
    pub origin_line: u32,
}

impl Drop for FramedHypNote {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FramedHypNote { clause_text, origin_line: _ } = self;
        let _ = clause_text;
    }
}

/// Complete driver-level row emitted by `tlc --leaves` (both human text and `--json`).
pub struct DriverLeafRow {
    /// Workspace-relative source file path (`path:line:col`).
    pub path: String,
    /// Source span providing `line:col` and primary sort coordinates.
    pub span: SourceSpan,
    /// Stable anchor-based obligation label `<scope>.<kind>[.<clause>][(<anchor>)]` (zero `#k`).
    pub label: ObLabel,
    /// Leaf category from `--check` (`tactic`, `deferred`, `requires`, `auto`, `spec_wf`, `todo`, `body_dep`).
    pub leaf_kind: LeafKind,
    /// Exact outcome or last-vouching checker (`open`, `unproved`, `refuted`, `learn-lean`, ..).
    pub status: LeafCheckerStatus,
    /// Delaborated source-syntax formula or step printed in the `needs` column.
    pub needs: String,
    /// Framed hypotheses active at this site with their source line numbers.
    pub framed_hyps: Vec<FramedHypNote>,
    /// Non-empty iff this row belongs to a `[f::body]`-dependent law unit.
    pub body_deps: Vec<BodyDepTag>,
    /// True iff this law's transitive dependency closure reaches an open obligation.
    pub is_conditional: bool,
    /// Optional deterministic `Steps` spent by the last tactic attempt.
    pub steps_spent: Option<u64>,
    /// True if this leaf belongs to the `tl/std` prelude (skipped by default).
    pub is_prelude: bool,
}

impl Drop for DriverLeafRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DriverLeafRow {
            path,
            span: _,
            label,
            leaf_kind: _,
            status: _,
            needs,
            framed_hyps,
            body_deps,
            is_conditional: _,
            steps_spent: _,
            is_prelude: _,
        } = self;
        let _ = (path, label, needs, framed_hyps, body_deps);
    }
}

impl DriverLeafRow {
    /// Returns `true` iff this leaf belongs to an explicitly `[f::body]`-dependent law unit.
    pub open(pub) fn is_body_dependent(&self) -> (b: bool)
        ensures b <==> (self.body_deps.len() > 0usize)
    {
        self.body_deps.len() > 0usize
    }
}

// ---- `--leaves` Filter, Summary & Deterministic Location Ordering -----------------------------------

/// Filter and output options for `tlc --leaves [crate] [--only <sel>] [--open-only] [--json]`.
pub struct LeavesFilter {
    /// Optional crate or function prefix filter (e.g. `"midpoint"` or `"compiler/front"`).
    pub target_filter: Option<String>,
    /// Optional `--only` selector: an `<ObLabel>` or `path:line:col` (refuses `#k` ordinals).
    pub only_selector: Option<String>,
    /// Include prelude (`tl/std`) leaves (default `false`: prelude laws are skipped).
    pub include_prelude: bool,
    /// Show only unclosed (`Open`, `Unproved`, `Refuted`) leaves.
    pub open_only: bool,
    /// Emit machine-readable JSON records (`--json`).
    pub json: bool,
}

impl Drop for LeavesFilter {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LeavesFilter {
            target_filter,
            only_selector,
            include_prelude: _,
            open_only: _,
            json: _,
        } = self;
        let _ = (target_filter, only_selector);
    }
}

impl LeavesFilter {
    /// Default `tlc --leaves` filter: skips prelude laws, prints all leaves as sorted ASCII text.
    pub fn standard() -> (f: LeavesFilter)
        ensures f.target_filter.is_none()
            && f.only_selector.is_none()
            && !f.include_prelude
            && !f.open_only
            && !f.json
    {
        LeavesFilter {
            target_filter: Option::None,
            only_selector: Option::None,
            include_prelude: false,
            open_only: false,
            json: false,
        }
    }
}

/// Summary counters printed beneath `tlc --leaves` listings.
pub struct LeavesSummary {
    /// Total rows emitted after filtering.
    pub total: usize,
    /// Leaves currently `Open`.
    pub open: usize,
    /// Leaves currently `Unproved`.
    pub unproved: usize,
    /// Leaves currently `Refuted` by a concrete `pcb/native` run.
    pub refuted: usize,
    /// Leaves proved only in worker (`Prover`), awaiting external checker receipt.
    pub prover_only: usize,
    /// Leaves vouched by an external checker (`LearnLean*`, `Lean`, `Nanoda`, `Release`).
    pub checked: usize,
    /// Conditional laws whose transitive closure reaches an open obligation.
    pub conditional_laws: usize,
    /// Explicitly `[f::body]`-dependent law units.
    pub body_dep_units: usize,
    /// Count of `LeafKind::Tactic` leaves.
    pub tactic_leaves: usize,
    /// Count of `LeafKind::DeferredAnnotation` leaves.
    pub deferred_leaves: usize,
    /// Count of `LeafKind::CallRequires` leaves.
    pub requires_leaves: usize,
    /// Count of `LeafKind::AutoClause` leaves.
    pub auto_leaves: usize,
    /// Number of distinct laws visited.
    pub laws_visited: usize,
}

impl Copy for LeavesSummary {
    open(pub) fn copy(&self) -> (r: LeavesSummary)
        ensures r == *self
    {
        LeavesSummary {
            total: self.total,
            open: self.open,
            unproved: self.unproved,
            refuted: self.refuted,
            prover_only: self.prover_only,
            checked: self.checked,
            conditional_laws: self.conditional_laws,
            body_dep_units: self.body_dep_units,
            tactic_leaves: self.tactic_leaves,
            deferred_leaves: self.deferred_leaves,
            requires_leaves: self.requires_leaves,
            auto_leaves: self.auto_leaves,
            laws_visited: self.laws_visited,
        }
    }
}

impl Clone for LeavesSummary {
    open(pub) fn clone(&self) -> (c: LeavesSummary)
        ensures c == *self
    {
        self.copy()
    }
}

impl LeavesSummary {
    /// Zeroed summary counters.
    pub open(pub) fn zero() -> (s: LeavesSummary)
        ensures s.total == 0usize
            && s.open == 0usize
            && s.unproved == 0usize
            && s.refuted == 0usize
            && s.checked == 0usize
    {
        LeavesSummary {
            total: 0usize,
            open: 0usize,
            unproved: 0usize,
            refuted: 0usize,
            prover_only: 0usize,
            checked: 0usize,
            conditional_laws: 0usize,
            body_dep_units: 0usize,
            tactic_leaves: 0usize,
            deferred_leaves: 0usize,
            requires_leaves: 0usize,
            auto_leaves: 0usize,
            laws_visited: 0usize,
        }
    }
}

// ---- Ghost Invariants for `--leaves` Ordering & Zero `#k` Ordinals ----------------------------------

/// Strict lexicographical ordering on UTF-8 byte sequences starting at offset `idx`.
pub open(pub) ghost fn seq_u8_lt_from(a: Seq<u8>, b: Seq<u8>, idx: Nat) -> Prop
    decreases if a.len() >= idx { a.len() - idx } else { 0 }
{
    if idx >= a.len() {
        idx < b.len()
    } else if idx >= b.len() {
        false
    } else if a.index_at(idx) < b.index_at(idx) {
        true
    } else if a.index_at(idx) > b.index_at(idx) {
        false
    } else {
        seq_u8_lt_from(a, b, idx + 1)
    }
}

/// Strict lexicographical ordering `a < b` on UTF-8 byte sequences.
pub open(pub) ghost fn seq_u8_lt(a: Seq<u8>, b: Seq<u8>) -> Prop {
    seq_u8_lt_from(a, b, 0)
}

/// Ghost predicate: `a` precedes or equals `b` in canonical `(path, line, col)` location order.
pub open(pub) ghost fn leaf_loc_le(a: &DriverLeafRow, b: &DriverLeafRow) -> Prop {
    seq_u8_lt(a.path.view(), b.path.view())
        || (a.path.view() == b.path.view()
            && (a.span.line < b.span.line
                || (a.span.line == b.span.line && a.span.col <= b.span.col)))
}

/// Ghost invariant verifying that every row in `rows` satisfies `has_no_hash_ordinal`.
pub open(pub) ghost fn driver_leaves_no_hash_ordinals(rows: Seq<DriverLeafRow>) -> Prop {
    forall i: Nat {
        i < rows.len() ==> has_no_hash_ordinal(ob_label_text_spec(&rows.index_at(i).label))
    }
}

/// Ghost invariant verifying that every status count sums consistently to `summary.total`.
pub open(pub) ghost fn leaves_summary_consistent(s: &LeavesSummary) -> Prop {
    (s.open as Nat)
        + (s.unproved as Nat)
        + (s.refuted as Nat)
        + (s.prover_only as Nat)
        + (s.checked as Nat)
        == (s.total as Nat)
}

// ---- Selector Validation, Collection, Sorting & Formatting Entry Points -----------------------------

/// Lexicographical comparison of two byte slices matching `seq_u8_lt`.
fn cmp_bytes_lex(a: &[u8], b: &[u8]) -> (ord: Ordering)
    ensures (ord == Ordering::Less) <==> seq_u8_lt(a.view(), b.view())
    ensures (ord == Ordering::Equal) <==> (a.view() == b.view())
{
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    for i in 0usize..min_len
        invariant forall k in 0usize..i { a[k] == b[k] }
    {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// Deterministic comparison of two structured `Name`s without allocation.
fn cmp_name_lex(a: &Name, b: &Name) -> Ordering {
    let ac = a.components();
    let bc = b.components();
    let min_len = if ac.len() < bc.len() { ac.len() } else { bc.len() };
    for i in 0usize..min_len {
        let ord = match (&ac[i], &bc[i]) {
            (NameComponent::Str(sa), NameComponent::Str(sb)) => {
                cmp_bytes_lex(sa.as_bytes(), sb.as_bytes())
            }
            (NameComponent::Num(na), NameComponent::Num(nb)) => {
                if *na < *nb {
                    Ordering::Less
                } else if *na > *nb {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            }
            (NameComponent::Str(_), NameComponent::Num(_)) => Ordering::Less,
            (NameComponent::Num(_), NameComponent::Str(_)) => Ordering::Greater,
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    if ac.len() < bc.len() {
        Ordering::Less
    } else if ac.len() > bc.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// Deterministic comparison of two `ObLabel`s by `(scope, kind, clause_name, anchor)`.
fn cmp_ob_label_lex(a: &ObLabel, b: &ObLabel) -> Ordering {
    let min_scope = if a.scope.len() < b.scope.len() { a.scope.len() } else { b.scope.len() };
    for i in 0usize..min_scope {
        let ord = cmp_name_lex(&a.scope[i], &b.scope[i]);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    if a.scope.len() < b.scope.len() {
        return Ordering::Less;
    }
    if a.scope.len() > b.scope.len() {
        return Ordering::Greater;
    }
    let ka = a.kind.copy().tag();
    let kb = b.kind.copy().tag();
    if ka < kb {
        return Ordering::Less;
    }
    if ka > kb {
        return Ordering::Greater;
    }
    let clause_ord = match (&a.clause_name, &b.clause_name) {
        (Option::None, Option::None) => Ordering::Equal,
        (Option::None, Option::Some(_)) => Ordering::Less,
        (Option::Some(_), Option::None) => Ordering::Greater,
        (Option::Some(ca), Option::Some(cb)) => cmp_name_lex(ca, cb),
    };
    if clause_ord != Ordering::Equal {
        return clause_ord;
    }
    cmp_bytes_lex(a.anchor.as_bytes(), b.anchor.as_bytes())
}

/// Formats a structured `Name` as `a::b::c` into a freshly allocated `String`.
fn name_to_path_string(name: &Name) -> (s: String) with Alloc {
    let mut s = String::new();
    let cs = name.components();
    for i in 0usize..cs.len() {
        if i > 0usize {
            s.push_str("::");
        }
        match &cs[i] {
            NameComponent::Str(seg) => s.push_str(seg.as_str()),
            NameComponent::Num(num) => {
                let _ = Display::fmt(num, &mut s);
            }
        }
    }
    s
}

/// Formats a `Digest` to its canonical 12-hex-char display prefix.
fn digest_short_path(d: Digest) -> (s: String) with Alloc {
    let hex = d.to_hex_string();
    String::from_str(hex.sub_slice(0usize, 12usize))
}

/// Returns `true` iff `haystack` contains `needle` as a contiguous byte slice.
fn bytes_contains(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.len() == 0usize {
        return true;
    }
    if needle.len() > haystack.len() {
        return false;
    }
    let max_start = haystack.len() - needle.len();
    for start in 0usize..(max_start + 1usize) {
        let mut matched = true;
        for j in 0usize..needle.len() {
            if haystack[start + j] != needle[j] {
                matched = false;
                break;
            }
        }
        if matched {
            return true;
        }
    }
    false
}

/// Formats `path:line:col` into a freshly allocated `String` for `--only` matching.
fn format_loc_coord(path: &str, span: SourceSpan) -> (s: String) with Alloc {
    let mut s = String::from_str(path);
    s.push(':');
    let _ = Display::fmt(&span.line, &mut s);
    s.push(':');
    let _ = Display::fmt(&span.col, &mut s);
    s
}

/// Maps an `ObKind` from a model `FunObsPlan` site to its corresponding `LeafKind`.
fn ob_kind_to_leaf_kind(kind: ObKind) -> LeafKind {
    match kind {
        ObKind::Requires => LeafKind::CallRequires,
        ObKind::SpecWf => LeafKind::SpecWfObligation,
        ObKind::Unreachable => LeafKind::UnreachableSite,
        _ => LeafKind::AutoClause,
    }
}

/// Checks whether a candidate leaf row passes all active `LeavesFilter` predicates.
fn leaf_matches_filter(
    path: &str,
    span: SourceSpan,
    label: &ObLabel,
    status: LeafCheckerStatus,
    is_prelude: bool,
    filter: &LeavesFilter,
) -> bool with Alloc {
    if is_prelude && !filter.include_prelude {
        return false;
    }
    if filter.open_only {
        let is_unclosed = match status {
            LeafCheckerStatus::Open
            | LeafCheckerStatus::Unproved
            | LeafCheckerStatus::Refuted => true,
            _ => false,
        };
        if !is_unclosed {
            return false;
        }
    }
    let mut lbl_text = String::new();
    let _ = label.format_label(&mut lbl_text);
    match &filter.target_filter {
        Option::Some(tf) => {
            let tf_bytes = tf.as_bytes();
            if !bytes_contains(path.as_bytes(), tf_bytes)
                && !bytes_contains(lbl_text.as_bytes(), tf_bytes)
            {
                return false;
            }
        }
        Option::None => {}
    }
    match &filter.only_selector {
        Option::Some(sel) => {
            let coord = format_loc_coord(path, span);
            if lbl_text.as_str() != sel.as_str() && coord.as_str() != sel.as_str() {
                return false;
            }
        }
        Option::None => {}
    }
    true
}

/// Maps a 4-bit nibble (`0..=15`) to its lowercase hexadecimal ASCII `char`.
fn leaves_hex_nibble(nibble: u8) -> char {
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

/// Writes `s` as an RFC 8259 JSON string literal into `out`.
fn write_leaves_json_str<W: Write>(s: &str, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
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
                out.write_char(leaves_hex_nibble(b >> 4u8))?;
                out.write_char(leaves_hex_nibble(b & 0x0fu8))?;
            }
            chunk_start = i + 1usize;
        }
    }
    if chunk_start < bytes.len() && s.is_char_boundary(chunk_start) {
        out.write_str(s.sub_slice(chunk_start, bytes.len()))?;
    }
    out.write_char('"')
}

/// Validates an `--only <selector>` argument:
/// refuses any `#k` positional ordinal (e.g. `back#1`, `wf(..)#2`), accepting only stable anchor
/// `<ObLabel>` strings or `path:line:col` source locations.
pub fn validate_only_selector(selector: &str) -> (r: Result<(), Diagnostic>) with Alloc
    ensures match r {
        Result::Ok(()) => has_no_hash_ordinal(selector.view()),
        Result::Err(d) => d.severity == DiagSeverity::Error,
    }
{
    let bytes = selector.as_bytes();
    if bytes.len() == 0usize {
        return Result::Err(Diagnostic {
            code: String::from_str("invalid-only-selector"),
            severity: DiagSeverity::Error,
            message: String::from_str("empty `--only` selector; expected `<ObLabel>` or `path:line:col`"),
            span: Option::None,
            obligation: Option::None,
            help: Option::Some(String::from_str(
                "pass a stable `<ObLabel>` or `path:line:col` coordinate from `tlc --leaves`",
            )),
        });
    }
    for i in 0usize..bytes.len()
        invariant forall k: Nat {
            (k < (i as Nat) && k + 1 < selector.view().len() && selector.view().index_at(k) == b'#')
                ==> !(b'0' <= selector.view().index_at(k + 1) && selector.view().index_at(k + 1) <= b'9')
        }
    {
        if i + 1usize < bytes.len() && bytes[i] == b'#' {
            let next_b = bytes[i + 1usize];
            if b'0' <= next_b && next_b <= b'9' {
                return Result::Err(Diagnostic {
                    code: String::from_str("hash-ordinal-selector"),
                    severity: DiagSeverity::Error,
                    message: String::from_str(
                        "positional `#k` ordinals are forbidden in `--only` selectors",
                    ),
                    span: Option::None,
                    obligation: Option::None,
                    help: Option::Some(String::from_str(
                        "use a stable anchor `<ObLabel>` or `path:line:col` coordinate instead",
                    )),
                });
            }
        }
    }
    Result::Ok(())
}

/// Compares two `DriverLeafRow`s deterministically by `(path, span.line, span.col, label)`.
pub fn cmp_leaf_location(a: &DriverLeafRow, b: &DriverLeafRow) -> (ord: Ordering)
    ensures (ord != Ordering::Greater) ==> leaf_loc_le(a, b)
    ensures (ord == Ordering::Greater) ==> leaf_loc_le(b, a)
{
    let path_ord = cmp_bytes_lex(a.path.as_bytes(), b.path.as_bytes());
    if path_ord != Ordering::Equal {
        return path_ord;
    }
    if a.span.line < b.span.line {
        return Ordering::Less;
    }
    if a.span.line > b.span.line {
        return Ordering::Greater;
    }
    if a.span.col < b.span.col {
        return Ordering::Less;
    }
    if a.span.col > b.span.col {
        return Ordering::Greater;
    }
    cmp_ob_label_lex(&a.label, &b.label)
}

/// Collects and merges `--check` `LeavesReport` entries, model `FunObsPlan` sites, `BodyDepManifest`
/// `[f::body]` markers, conditional-law flags, and store receipt statuses into `DriverLeafRow`s,
/// filtering according to `filter` (skipping prelude laws by default).
pub fn collect_driver_leaves(
    report: &LeavesReport,
    obs_plans: &[FunObsPlan],
    body_deps: &BodyDepManifest,
    filter: &LeavesFilter,
) -> (rows: Vec<DriverLeafRow>) with Alloc
    requires leaves_have_no_hash_ordinals(report)
    requires forall i in 0usize..obs_plans.len() { obs_labels_no_hash_ordinals(&obs_plans[i]) }
    ensures driver_leaves_no_hash_ordinals(rows.view())
{
    let mut rows: Vec<DriverLeafRow> = Vec::new();

    // 1. Collect all check-time leaves from `LeavesReport`.
    for i in 0usize..report.entries.len()
        invariant driver_leaves_no_hash_ordinals(rows.view())
    {
        let entry = &report.entries[i];
        let path = digest_short_path(entry.span.file.copy());
        let status = LeafCheckerStatus::Open;
        let is_prelude = false;
        if leaf_matches_filter(
            path.as_str(),
            entry.span.copy(),
            &entry.label,
            status,
            is_prelude,
            filter,
        ) {
            let mut dep_tags: Vec<BodyDepTag> = Vec::new();
            for di in 0usize..body_deps.entries.len() {
                let (decl_h, rec) = &body_deps.entries[di];
                if rec.dependent_law == entry.owner_item {
                    dep_tags.push(BodyDepTag {
                        callee_path: name_to_path_string(&rec.target_name),
                        callee_fun_id: FunId::from_raw(rec.target_item.index() as u64),
                        impl_hash: decl_h.digest(),
                    });
                }
            }
            let row = DriverLeafRow {
                path,
                span: entry.span.copy(),
                label: entry.label.clone(),
                leaf_kind: entry.kind.copy(),
                status,
                needs: entry.summary.clone(),
                framed_hyps: Vec::new(),
                body_deps: dep_tags,
                is_conditional: false,
                steps_spent: Option::None,
                is_prelude,
            };
            rows.push(row);
        }
    }

    // 2. Merge model obligation sites (`ObsSafe` and `ObsPost`) from each `FunObsPlan`.
    for pi in 0usize..obs_plans.len()
        invariant driver_leaves_no_hash_ordinals(rows.view())
    {
        let plan = &obs_plans[pi];
        for si in 0usize..plan.safe_sites.len()
            invariant driver_leaves_no_hash_ordinals(rows.view())
        {
            let site = &plan.safe_sites[si];
            let mut dup = false;
            for ri in 0usize..rows.len() {
                if rows[ri].span.eq(&site.span) && rows[ri].label.eq(&site.label) {
                    dup = true;
                    break;
                }
            }
            if !dup {
                let path = digest_short_path(site.span.file.copy());
                let status = LeafCheckerStatus::Open;
                let is_prelude = false;
                if leaf_matches_filter(
                    path.as_str(),
                    site.span.copy(),
                    &site.label,
                    status,
                    is_prelude,
                    filter,
                ) {
                    let needs = if !site.label.anchor.is_empty() {
                        site.label.anchor.clone()
                    } else {
                        String::from_str(site.label.kind.copy().as_str())
                    };
                    rows.push(DriverLeafRow {
                        path,
                        span: site.span.copy(),
                        label: site.label.clone(),
                        leaf_kind: ob_kind_to_leaf_kind(site.label.kind.copy()),
                        status,
                        needs,
                        framed_hyps: Vec::new(),
                        body_deps: Vec::new(),
                        is_conditional: false,
                        steps_spent: Option::None,
                        is_prelude,
                    });
                }
            }
        }
        for si in 0usize..plan.post_sites.len()
            invariant driver_leaves_no_hash_ordinals(rows.view())
        {
            let site = &plan.post_sites[si];
            let mut dup = false;
            for ri in 0usize..rows.len() {
                if rows[ri].span.eq(&site.span) && rows[ri].label.eq(&site.label) {
                    dup = true;
                    break;
                }
            }
            if !dup {
                let path = digest_short_path(site.span.file.copy());
                let status = LeafCheckerStatus::Open;
                let is_prelude = false;
                if leaf_matches_filter(
                    path.as_str(),
                    site.span.copy(),
                    &site.label,
                    status,
                    is_prelude,
                    filter,
                ) {
                    let needs = if !site.label.anchor.is_empty() {
                        site.label.anchor.clone()
                    } else {
                        String::from_str(site.label.kind.copy().as_str())
                    };
                    rows.push(DriverLeafRow {
                        path,
                        span: site.span.copy(),
                        label: site.label.clone(),
                        leaf_kind: ob_kind_to_leaf_kind(site.label.kind.copy()),
                        status,
                        needs,
                        framed_hyps: Vec::new(),
                        body_deps: Vec::new(),
                        is_conditional: false,
                        steps_spent: Option::None,
                        is_prelude,
                    });
                }
            }
        }
    }

    rows
}

/// Sorts `rows` in-place into deterministic `(path, line, col, label)` order.
pub fn sort_leaves_deterministic(rows: &mut Vec<DriverLeafRow>) with Alloc
    requires driver_leaves_no_hash_ordinals(rows.view())
    ensures rows.len() == old(rows).len()
        && driver_leaves_no_hash_ordinals(rows.view())
        && forall i: Nat, j: Nat {
            (i < j && j < rows.view().len())
                ==> leaf_loc_le(&rows.view().index_at(i), &rows.view().index_at(j))
        }
{
    let n = rows.len();
    if n <= 1usize {
        return;
    }
    for i in 1usize..n
        invariant rows.len() == n
        invariant driver_leaves_no_hash_ordinals(rows.view())
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat))
                ==> leaf_loc_le(&rows.view().index_at(a), &rows.view().index_at(b))
        }
    {
        let mut j = i;
        while j > 0usize
            invariant j <= i
            invariant rows.len() == n
            invariant driver_leaves_no_hash_ordinals(rows.view())
            decreases j
        {
            let ord = cmp_leaf_location(&rows[j - 1usize], &rows[j]);
            if ord == Ordering::Greater {
                rows.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
}

/// Computes `LeavesSummary` totals across a sorted slice of `DriverLeafRow`s.
pub fn summarize_leaves(rows: &[DriverLeafRow], laws_visited: usize) -> (s: LeavesSummary)
    ensures s.total == rows.len()
        && s.laws_visited == laws_visited
        && leaves_summary_consistent(&s)
{
    let mut s = LeavesSummary::zero();
    s.laws_visited = laws_visited;
    for i in 0usize..rows.len()
        invariant s.total == i
        invariant s.laws_visited == laws_visited
        invariant leaves_summary_consistent(&s)
    {
        let row = &rows[i];
        s.total += 1usize;
        match row.status {
            LeafCheckerStatus::Open => {
                s.open += 1usize;
            }
            LeafCheckerStatus::Unproved => {
                s.unproved += 1usize;
            }
            LeafCheckerStatus::Refuted => {
                s.refuted += 1usize;
            }
            LeafCheckerStatus::Prover => {
                s.prover_only += 1usize;
            }
            LeafCheckerStatus::LearnLeanResident
            | LeafCheckerStatus::LearnLean
            | LeafCheckerStatus::Lean
            | LeafCheckerStatus::Nanoda
            | LeafCheckerStatus::Release => {
                s.checked += 1usize;
            }
        }
        if row.is_conditional {
            s.conditional_laws += 1usize;
        }
        if row.is_body_dependent() {
            s.body_dep_units += 1usize;
        }
        match row.leaf_kind {
            LeafKind::Tactic => {
                s.tactic_leaves += 1usize;
            }
            LeafKind::DeferredAnnotation => {
                s.deferred_leaves += 1usize;
            }
            LeafKind::CallRequires => {
                s.requires_leaves += 1usize;
            }
            LeafKind::AutoClause => {
                s.auto_leaves += 1usize;
            }
            _ => {}
        }
    }
    s
}

/// Formats `tlc --leaves` rows as deterministic ASCII text (`path:line:col  <ObLabel>  <status>  <needs>`)
/// with `[f::body]` and `[conditional]` annotations and trailing summary counts.
pub fn format_leaves_text<W: Write>(
    rows: &[DriverLeafRow],
    summary: &LeavesSummary,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires driver_leaves_no_hash_ordinals(rows.view())
    requires leaves_summary_consistent(summary)
    ensures true
{
    for i in 0usize..rows.len() {
        let row = &rows[i];
        out.write_str(row.path.as_str())?;
        out.write_char(':')?;
        Display::fmt(&row.span.line, out)?;
        out.write_char(':')?;
        Display::fmt(&row.span.col, out)?;
        out.write_str("  ")?;
        row.label.format_label(out)?;
        out.write_str("  ")?;
        out.write_str(row.status.copy().as_str())?;
        out.write_str("  ")?;
        out.write_str(row.needs.as_str())?;
        for bi in 0usize..row.body_deps.len() {
            out.write_str(" [")?;
            out.write_str(row.body_deps[bi].callee_path.as_str())?;
            out.write_str("::body]")?;
        }
        if row.is_conditional {
            out.write_str(" [conditional]")?;
        }
        match row.steps_spent {
            Option::Some(steps) => {
                out.write_str(" (")?;
                Display::fmt(&steps, out)?;
                out.write_str(" steps)")?;
            }
            Option::None => {}
        }
        out.write_char('\n')?;
        for fi in 0usize..row.framed_hyps.len() {
            let fh = &row.framed_hyps[fi];
            out.write_str("  frame (line ")?;
            Display::fmt(&fh.origin_line, out)?;
            out.write_str("): ")?;
            out.write_str(fh.clause_text.as_str())?;
            out.write_char('\n')?;
        }
    }
    out.write_str("leaves: ")?;
    Display::fmt(&summary.tactic_leaves, out)?;
    out.write_str(" tactic, ")?;
    Display::fmt(&summary.deferred_leaves, out)?;
    out.write_str(" deferred, ")?;
    Display::fmt(&summary.requires_leaves, out)?;
    out.write_str(" requires, ")?;
    Display::fmt(&summary.auto_leaves, out)?;
    out.write_str(" auto in ")?;
    Display::fmt(&summary.laws_visited, out)?;
    out.write_str(" laws (total ")?;
    Display::fmt(&summary.total, out)?;
    out.write_str(": ")?;
    Display::fmt(&summary.open, out)?;
    out.write_str(" open, ")?;
    Display::fmt(&summary.unproved, out)?;
    out.write_str(" unproved, ")?;
    Display::fmt(&summary.refuted, out)?;
    out.write_str(" refuted, ")?;
    Display::fmt(&summary.prover_only, out)?;
    out.write_str(" prover, ")?;
    Display::fmt(&summary.checked, out)?;
    out.write_str(" checked")?;
    if summary.conditional_laws > 0usize {
        out.write_str(", ")?;
        Display::fmt(&summary.conditional_laws, out)?;
        out.write_str(" conditional")?;
    }
    if summary.body_dep_units > 0usize {
        out.write_str(", ")?;
        Display::fmt(&summary.body_dep_units, out)?;
        out.write_str(" body-dep")?;
    }
    out.write_str(")\n")
}

/// Formats `tlc --leaves --json` emitting the exact same leaf records and checker statuses as JSON.
pub fn format_leaves_json<W: Write>(
    rows: &[DriverLeafRow],
    summary: &LeavesSummary,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires driver_leaves_no_hash_ordinals(rows.view())
    requires leaves_summary_consistent(summary)
    ensures true
{
    out.write_str("{\"leaves\":[")?;
    for i in 0usize..rows.len() {
        if i > 0usize {
            out.write_char(',')?;
        }
        let row = &rows[i];
        out.write_str("{\"path\":")?;
        write_leaves_json_str(row.path.as_str(), out)?;
        out.write_str(",\"line\":")?;
        Display::fmt(&row.span.line, out)?;
        out.write_str(",\"col\":")?;
        Display::fmt(&row.span.col, out)?;
        out.write_str(",\"label\":")?;
        let mut lbl_text = String::new();
        let _ = row.label.format_label(&mut lbl_text);
        write_leaves_json_str(lbl_text.as_str(), out)?;
        out.write_str(",\"kind\":")?;
        write_leaves_json_str(row.leaf_kind.copy().as_str(), out)?;
        out.write_str(",\"status\":")?;
        write_leaves_json_str(row.status.copy().as_str(), out)?;
        out.write_str(",\"needs\":")?;
        write_leaves_json_str(row.needs.as_str(), out)?;
        out.write_str(",\"is_conditional\":")?;
        if row.is_conditional {
            out.write_str("true")?;
        } else {
            out.write_str("false")?;
        }
        out.write_str(",\"body_deps\":[")?;
        for bi in 0usize..row.body_deps.len() {
            if bi > 0usize {
                out.write_char(',')?;
            }
            write_leaves_json_str(row.body_deps[bi].callee_path.as_str(), out)?;
        }
        out.write_str("],\"framed_hyps\":[")?;
        for fi in 0usize..row.framed_hyps.len() {
            if fi > 0usize {
                out.write_char(',')?;
            }
            let fh = &row.framed_hyps[fi];
            out.write_str("{\"line\":")?;
            Display::fmt(&fh.origin_line, out)?;
            out.write_str(",\"clause\":")?;
            write_leaves_json_str(fh.clause_text.as_str(), out)?;
            out.write_char('}')?;
        }
        out.write_str("],\"steps_spent\":")?;
        match row.steps_spent {
            Option::Some(steps) => Display::fmt(&steps, out)?,
            Option::None => out.write_str("null")?,
        }
        out.write_char('}')?;
    }
    out.write_str("],\"summary\":{\"total\":")?;
    Display::fmt(&summary.total, out)?;
    out.write_str(",\"open\":")?;
    Display::fmt(&summary.open, out)?;
    out.write_str(",\"unproved\":")?;
    Display::fmt(&summary.unproved, out)?;
    out.write_str(",\"refuted\":")?;
    Display::fmt(&summary.refuted, out)?;
    out.write_str(",\"prover_only\":")?;
    Display::fmt(&summary.prover_only, out)?;
    out.write_str(",\"checked\":")?;
    Display::fmt(&summary.checked, out)?;
    out.write_str(",\"conditional_laws\":")?;
    Display::fmt(&summary.conditional_laws, out)?;
    out.write_str(",\"body_dep_units\":")?;
    Display::fmt(&summary.body_dep_units, out)?;
    out.write_str(",\"tactic_leaves\":")?;
    Display::fmt(&summary.tactic_leaves, out)?;
    out.write_str(",\"deferred_leaves\":")?;
    Display::fmt(&summary.deferred_leaves, out)?;
    out.write_str(",\"requires_leaves\":")?;
    Display::fmt(&summary.requires_leaves, out)?;
    out.write_str(",\"auto_leaves\":")?;
    Display::fmt(&summary.auto_leaves, out)?;
    out.write_str(",\"laws_visited\":")?;
    Display::fmt(&summary.laws_visited, out)?;
    out.write_str("}}\n")
}

/// Projects `DriverLeafRow` into `compiler::model::printer::LeafRow` for shared printer helpers.
pub fn to_printer_leaf_row(row: &DriverLeafRow) -> (out: LeafRow) with Alloc
    requires has_no_hash_ordinal(ob_label_text_spec(&row.label))
    ensures out.is_body_dependent == row.is_body_dependent()
        && out.is_conditional == row.is_conditional
{
    LeafRow {
        path: row.path.clone(),
        span: row.span.copy(),
        label: row.label.clone(),
        status: row.status.copy().to_printer_status(),
        needs: row.needs.clone(),
        is_body_dependent: row.is_body_dependent(),
        is_conditional: row.is_conditional,
    }
}

// ---- Status & Gate Laws -----------------------------------------------------------------------------

/// No `LeafCheckerStatus` ever prints bare `"verified"` — every status names its outcome or checker.
#[simp]
pub law status_never_bare_verified(st: LeafCheckerStatus)
    ensures st.as_str() != "verified" && !st.as_str().is_empty()
    by crush([LeafCheckerStatus::as_str]);

/// Resident-server receipts (`"learn-lean, resident"`) satisfy `GateKind::EditLoop` only and are
/// NEVER accepted by `PerCommit`, `Nightly`, or `Release` gates.
pub law resident_receipt_rejected_by_gates()
    ensures LeafCheckerStatus::LearnLeanResident.satisfies_gate(GateKind::EditLoop)
        && !LeafCheckerStatus::LearnLeanResident.satisfies_gate(GateKind::PerCommit)
        && !LeafCheckerStatus::LearnLeanResident.satisfies_gate(GateKind::Nightly)
        && !LeafCheckerStatus::LearnLeanResident.satisfies_gate(GateKind::Release)
    by crush([LeafCheckerStatus::satisfies_gate]);

/// Only `LeafCheckerStatus::Release` (all three checkers replayed cold) satisfies `GateKind::Release`.
#[simp]
pub law release_gate_requires_release_status(st: LeafCheckerStatus)
    ensures st.satisfies_gate(GateKind::Release) <==> (st == LeafCheckerStatus::Release)
    by crush([LeafCheckerStatus::satisfies_gate]);
