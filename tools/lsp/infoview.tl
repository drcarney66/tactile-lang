//! Lean-style goals-and-leaves LSP infoview with strict checker provenance (`tools/lsp/infoview.tl`).
//!
//! L9 userland LSP infoview module:
//! - Computes the live Lean-style goals-and-leaves panel at any editor cursor position by joining
//!   `tools::query::leaves::LeafView`, `tools::query::receipts::ReceiptView`, and
//!   `tools::query::tests::Queries` at the active `tools::server::graph::ServerGraph` revision.
//! - **Exact checker provenance ALWAYS labelled — NEVER bare `"verified"`:**
//!   - `"open"` — not yet proved;
//!   - `"unproved"` — tactic failed to close the goal;
//!   - `"refuted"` — concrete `pcb/native` run falsified the obligation;
//!   - `"prover, unchecked"` — tactic worker produced a candidate, not yet admitted by any checker;
//!   - `"learn-lean, resident"` — edit-loop resident server (non-gate, explicitly badged);
//!   - `"learn-lean"` — fresh supervised `learn-lean` process receipt;
//!   - `"Lean 4.35"` — fresh Lean 4.35 `tl-replay` cross-check receipt;
//!   - `"nanoda"` — fresh `nanoda_bin --hard` cross-check receipt;
//!   - `"release: all three"` — cold single-process replay across all three release checkers.
//! - Surfaces conditional-law badges (`[conditional: N open]`), explicit `[f::body]` body-dep
//!   badges, framed loop-head hypotheses with originating source line numbers,
//!  and zero `#k` positional ordinals on every `ObLabel`.

use compiler::driver::leaves::{BodyDepTag, FramedHypNote, LeafCheckerStatus};
use compiler::front::proof_types::LeafKind;
use compiler::driver::queries::QueryRev;
use compiler::query::hir::ItemId;
use compiler::query::model::ObPart;
use door::types::{
    Digest, ObLabel, SourceSpan, has_no_hash_ordinal, ob_label_text_spec,
};
use kernel::receipts::GateKind;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::fmt::Display;
use std::tools::json::JsonValue;
use std::tools::store::ObjectKey;
use tactics_api::attrs::simp;
use tools::query::leaves::{LeafEntryView, LeavesSummaryView};
use tools::query::receipts::ReceiptView;
use tools::query::tests::Queries;
use tools::server::graph::StepCalibration;

// ---- Exact Checker-Attributed Infoview Labels -------------------------------------------------------

/// Exact infoview badge text for `LeafCheckerStatus::Open`.
pub const INFOVIEW_LABEL_OPEN: &'static str = "open";

/// Exact infoview badge text for `LeafCheckerStatus::Unproved`.
pub const INFOVIEW_LABEL_UNPROVED: &'static str = "unproved";

/// Exact infoview badge text for `LeafCheckerStatus::Refuted`.
pub const INFOVIEW_LABEL_REFUTED: &'static str = "refuted";

/// Exact infoview badge text for `LeafCheckerStatus::Prover` (explicitly marked unchecked).
pub const INFOVIEW_LABEL_PROVER: &'static str = "prover, unchecked";

/// Exact infoview badge text for `LeafCheckerStatus::LearnLeanResident` (edit-loop only).
pub const INFOVIEW_LABEL_LEARN_LEAN_RESIDENT: &'static str = "learn-lean, resident";

/// Exact infoview badge text for `LeafCheckerStatus::LearnLean` (fresh supervised process).
pub const INFOVIEW_LABEL_LEARN_LEAN: &'static str = "learn-lean";

/// Exact infoview badge text for `LeafCheckerStatus::Lean` (Lean 4.35 `tl-replay`).
pub const INFOVIEW_LABEL_LEAN: &'static str = "Lean 4.35";

/// Exact infoview badge text for `LeafCheckerStatus::Nanoda` (`nanoda_bin --hard`).
pub const INFOVIEW_LABEL_NANODA: &'static str = "nanoda";

/// Exact infoview badge text for `LeafCheckerStatus::Release` (all three checkers cold).
pub const INFOVIEW_LABEL_RELEASE: &'static str = "release: all three";

/// Maps a `LeafCheckerStatus` to its exact human-readable LSP infoview provenance label.
///
/// Always names the exact outcome or checker (including `"prover, unchecked"`,
/// `"learn-lean, resident"`, `"Lean 4.35"`, `"nanoda"`, `"release: all three"`) and NEVER
/// returns bare `"verified"`.
pub open(pub) fn infoview_status_label(status: LeafCheckerStatus) -> (label: &'static str)
    ensures !label.is_empty() && label != "verified"
    ensures (status == LeafCheckerStatus::Prover) ==> (label == INFOVIEW_LABEL_PROVER)
    ensures (status == LeafCheckerStatus::LearnLeanResident)
        ==> (label == INFOVIEW_LABEL_LEARN_LEAN_RESIDENT)
    ensures (status == LeafCheckerStatus::LearnLean) ==> (label == INFOVIEW_LABEL_LEARN_LEAN)
    ensures (status == LeafCheckerStatus::Lean) ==> (label == INFOVIEW_LABEL_LEAN)
    ensures (status == LeafCheckerStatus::Nanoda) ==> (label == INFOVIEW_LABEL_NANODA)
    ensures (status == LeafCheckerStatus::Release) ==> (label == INFOVIEW_LABEL_RELEASE)
{
    match status {
        LeafCheckerStatus::Open => INFOVIEW_LABEL_OPEN,
        LeafCheckerStatus::Unproved => INFOVIEW_LABEL_UNPROVED,
        LeafCheckerStatus::Refuted => INFOVIEW_LABEL_REFUTED,
        LeafCheckerStatus::Prover => INFOVIEW_LABEL_PROVER,
        LeafCheckerStatus::LearnLeanResident => INFOVIEW_LABEL_LEARN_LEAN_RESIDENT,
        LeafCheckerStatus::LearnLean => INFOVIEW_LABEL_LEARN_LEAN,
        LeafCheckerStatus::Lean => INFOVIEW_LABEL_LEAN,
        LeafCheckerStatus::Nanoda => INFOVIEW_LABEL_NANODA,
        LeafCheckerStatus::Release => INFOVIEW_LABEL_RELEASE,
    }
}

/// Whether `status` is eligible to pass a counted per-commit or nightly gate
/// (excludes `Open`, `Unproved`, `Refuted`, `Prover`, and edit-loop `LearnLeanResident`).
pub open(pub) fn status_is_counted_gate_eligible(status: LeafCheckerStatus) -> (ok: bool)
    ensures ok <==> status.satisfies_gate(GateKind::PerCommit)
{
    status.satisfies_gate(GateKind::PerCommit)
}

// ---- Infoview Badges, Framed Hypotheses & Cursor Coordinates ----------------------------------------

/// Supplemental provenance or proof-debt badge rendered beside an obligation in the infoview.
pub enum InfoviewBadge {
    /// Law whose transitive proof closure reaches one or more open obligations (`[conditional]`).
    Conditional,
    /// Law explicitly unfolding a closed callee via `f::body` (`[<callee>::body]`).
    BodyDependent {
        /// Canonical path of the closed callee unfolded by `f::body`.
        callee_path: String,
    },
    /// Status came from the edit-loop resident server (`learn-lean, resident`, not gate-eligible).
    ResidentOnlyNonGate,
    /// Closed only by an untrusted tactic worker (`prover, unchecked`), awaiting checker admission.
    ProverUnchecked,
    /// Obligation arises from an open `todo` skeleton hole.
    TodoHole,
}

impl Drop for InfoviewBadge {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            InfoviewBadge::BodyDependent { callee_path } => {
                let _ = callee_path;
            }
            InfoviewBadge::Conditional
            | InfoviewBadge::ResidentOnlyNonGate
            | InfoviewBadge::ProverUnchecked
            | InfoviewBadge::TodoHole => {}
        }
    }
}

impl InfoviewBadge {
    /// Canonical single-byte discriminant (`0..=4`).
    pub open(pub) fn tag(&self) -> (t: u8)
        ensures t <= 4u8
    {
        match self {
            InfoviewBadge::Conditional => 0u8,
            InfoviewBadge::BodyDependent { .. } => 1u8,
            InfoviewBadge::ResidentOnlyNonGate => 2u8,
            InfoviewBadge::ProverUnchecked => 3u8,
            InfoviewBadge::TodoHole => 4u8,
        }
    }

    /// Renders a short ASCII badge tag (e.g. `"[conditional]"`, `"[resident, non-gate]"`).
    pub fn display_badge(&self) -> (text: String) with Alloc
        ensures !text.is_empty()
    {
        match self {
            InfoviewBadge::Conditional => String::from_str("[conditional]"),
            InfoviewBadge::BodyDependent { callee_path } => {
                let mut s = String::from_str("[");
                s.push_str(callee_path.as_str());
                s.push_str("::body]");
                s
            }
            InfoviewBadge::ResidentOnlyNonGate => String::from_str("[resident, non-gate]"),
            InfoviewBadge::ProverUnchecked => String::from_str("[unchecked]"),
            InfoviewBadge::TodoHole => String::from_str("[todo]"),
        }
    }
}

/// One local or framed hypothesis displayed in the Lean-style goal context.
pub struct GoalHypothesis {
    /// Optional clause or `assert` label (e.g. `"bounds"`, `"same"`).
    pub label: Option<String>,
    /// Delaborated Tactile source-syntax hypothesis formula.
    pub text: String,
    /// Originating 1-based source line for framed loop-head hypotheses.
    pub origin_line: Option<u32>,
    /// True when this hypothesis was automatically framed across a loop head.
    pub is_framed: bool,
}

impl Drop for GoalHypothesis {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GoalHypothesis { label, text, origin_line: _, is_framed: _ } = self;
        let _ = (label, text);
    }
}

impl GoalHypothesis {
    /// Converts a `FramedHypNote` into a framed `GoalHypothesis` preserving its originating line.
    pub fn from_framed_note(note: &FramedHypNote) -> (h: GoalHypothesis) with Alloc
        ensures h.is_framed && h.origin_line == Option::Some(note.origin_line)
    {
        GoalHypothesis {
            label: Option::None,
            text: note.clause_text.clone(),
            origin_line: Option::Some(note.origin_line),
            is_framed: true,
        }
    }
}

/// 1-based source cursor coordinate queried by the LSP infoview.
pub struct InfoviewCursor {
    /// Workspace-relative file path or LSP document URI.
    pub file_uri: String,
    /// 1-based source line number (`>= 1`).
    pub line: u32,
    /// 1-based source column number (`>= 1`).
    pub col: u32,
}

impl Drop for InfoviewCursor {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InfoviewCursor { file_uri, line: _, col: _ } = self;
        let _ = file_uri;
    }
}

/// Converts a 0-based LSP `(line, character)` coordinate into a 1-based `(line, col)` source pair.
pub open(pub) fn lsp_zero_based_to_source(lsp_line: u32, lsp_char: u32) -> (src: (u32, u32))
    requires lsp_line < u32::MAX && lsp_char < u32::MAX
    ensures src.0 == lsp_line + 1u32 && src.1 == lsp_char + 1u32
    ensures src.0 >= 1u32 && src.1 >= 1u32
{
    (lsp_line + 1u32, lsp_char + 1u32)
}

// ---- Goal State Entry & Infoview Snapshot -----------------------------------------------------------

/// One obligation or law goal displayed inside the Lean-style LSP infoview.
pub struct GoalStateEntry {
    /// Owning stable HIR `ItemId`.
    pub owner_item: ItemId,
    /// Stable anchor-based obligation label `<scope>.<kind>[.<clause>][(<anchor>)]` (zero `#k`).
    pub label: ObLabel,
    /// Canonical BLAKE3 digest of `label`.
    pub label_digest: Digest,
    /// Source span of this obligation site.
    pub span: SourceSpan,
    /// Workspace-relative source file path.
    pub source_path: String,
    /// Obligation partition (`ObsSafe` vs `ObsPost`).
    pub part: ObPart,
    /// Leaf category (`Tactic`, `DeferredAnnotation`, `CallRequires`, `AutoClause`,
    /// `SpecWfObligation`, `TodoHole`, `BodyDependentLaw`, etc.).
    pub leaf_kind: LeafKind,
    /// Exact structured outcome or last-vouching checker status.
    pub status: LeafCheckerStatus,
    /// Exact human-readable infoview provenance string (`infoview_status_label(status)`).
    pub status_label: &'static str,
    /// Canonical CLI/`--json` status token (`status.as_str()`, never `"verified"`).
    pub status_token: &'static str,
    /// Whether `status` satisfies a counted per-commit/nightly gate (false for `Prover` & resident).
    pub is_gate_eligible: bool,
    /// Optional content-addressed store key of the vouching `ObjectKind::Receipt`.
    pub receipt_key: Option<ObjectKey>,
    /// Optional pinned checker identity string from the receipt (e.g. `"learn-lean-gen-15ca658"`).
    pub checker_id: Option<String>,
    /// Delaborated Tactile source-syntax target formula (`needs`).
    pub needs_text: String,
    /// Active hypotheses at this site (including framed loop hypotheses with source lines).
    pub hypotheses: Vec<GoalHypothesis>,
    /// Supplemental badges (`[conditional]`, `[f::body]`, `[resident, non-gate]`, `[unchecked]`).
    pub badges: Vec<InfoviewBadge>,
    /// True iff this leaf belongs to a conditional law reaching an open obligation.
    pub is_conditional: bool,
    /// True iff this leaf belongs to an explicitly `[f::body]`-dependent law unit.
    pub is_body_dependent: bool,
    /// Optional deterministic `Steps` spent on the last proof attempt.
    pub steps_spent: Option<u64>,
    /// Optional advisory estimated wall-clock milliseconds via host `StepCalibration`.
    pub advisory_ms: Option<u64>,
}

impl Drop for GoalStateEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GoalStateEntry {
            owner_item: _,
            label,
            label_digest: _,
            span: _,
            source_path,
            part: _,
            leaf_kind: _,
            status: _,
            status_label: _,
            status_token: _,
            is_gate_eligible: _,
            receipt_key: _,
            checker_id,
            needs_text,
            hypotheses,
            badges,
            is_conditional: _,
            is_body_dependent: _,
            steps_spent: _,
            advisory_ms: _,
        } = self;
        let _ = (label, source_path, checker_id, needs_text, hypotheses, badges);
    }
}

/// Complete live infoview payload returned for `tactile/infoview` at a cursor position.
pub struct InfoviewSnapshot {
    /// Persistent build-graph revision (`ServerGraph.current_rev()`) at which this view was computed.
    pub rev: QueryRev,
    /// Queried editor cursor position (1-based line and column).
    pub cursor: InfoviewCursor,
    /// Enclosing resolved item at `cursor`, if any.
    pub enclosing_item: Option<ItemId>,
    /// Obligations directly active at or enclosing `cursor` (displayed in the "Goals" pane).
    pub goals_at_cursor: Vec<GoalStateEntry>,
    /// All non-prelude obligations and laws in the active file (displayed in the "Leaves" pane).
    pub file_leaves: Vec<GoalStateEntry>,
    /// Aggregate workspace/file leaf status counters.
    pub summary: LeavesSummaryView,
}

impl Drop for InfoviewSnapshot {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InfoviewSnapshot {
            rev: _,
            cursor,
            enclosing_item: _,
            goals_at_cursor,
            file_leaves,
            summary: _,
        } = self;
        let _ = (cursor, goals_at_cursor, file_leaves);
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: a `GoalStateEntry` carries exact checker provenance (never bare `"verified"`),
/// matches `infoview_status_label` / `as_str`, marks gate eligibility accurately, and has zero `#k`
/// positional ordinals on its `ObLabel`.
pub open(pub) ghost fn goal_entry_provenance_wf(entry: &GoalStateEntry) -> Prop {
    entry.status_label == infoview_status_label(entry.status)
        && entry.status_token == entry.status.as_str()
        && entry.status_label != "verified"
        && entry.status_token != "verified"
        && entry.is_gate_eligible == status_is_counted_gate_eligible(entry.status)
        && has_no_hash_ordinal(ob_label_text_spec(&entry.label))
}

/// Ghost predicate: every goal and leaf in `snap` satisfies `goal_entry_provenance_wf`.
pub open(pub) ghost fn infoview_snapshot_wf(snap: &InfoviewSnapshot) -> Prop {
    (forall i: Nat {
        i < snap.goals_at_cursor.view().len()
            ==> goal_entry_provenance_wf(&snap.goals_at_cursor.view().index_at(i))
    }) && (forall j: Nat {
        j < snap.file_leaves.view().len()
            ==> goal_entry_provenance_wf(&snap.file_leaves.view().index_at(j))
    })
}

/// Ghost predicate: whether `badges` contains a `InfoviewBadge::Conditional` badge.
pub open(pub) ghost fn has_conditional_badge_spec(badges: Seq<InfoviewBadge>) -> Prop {
    exists i: Nat {
        i < badges.len() && badges.index_at(i).tag() == 0u8
    }
}

// ---- Badge Collection, Entry Construction & Rendering -----------------------------------------------

/// Collects all supplemental provenance and proof-debt badges for `leaf` (`[conditional]`,
/// `[f::body]`, `[resident, non-gate]`, `[unchecked]`, `[todo]`).
pub fn collect_leaf_badges(leaf: &LeafEntryView) -> (badges: Vec<InfoviewBadge>) with Alloc
    ensures leaf.is_conditional ==> has_conditional_badge_spec(badges.view())
{
    let mut out: Vec<InfoviewBadge> = Vec::new();
    if leaf.is_conditional {
        out.push(InfoviewBadge::Conditional);
    }
    if leaf.status == LeafCheckerStatus::Prover {
        out.push(InfoviewBadge::ProverUnchecked);
    }
    if leaf.status == LeafCheckerStatus::LearnLeanResident {
        out.push(InfoviewBadge::ResidentOnlyNonGate);
    }
    if leaf.leaf_kind == LeafKind::TodoHole {
        out.push(InfoviewBadge::TodoHole);
    }
    for i in 0usize..leaf.body_deps.len()
        invariant leaf.is_conditional ==> has_conditional_badge_spec(out.view())
    {
        let dep: &BodyDepTag = &leaf.body_deps[i];
        out.push(InfoviewBadge::BodyDependent {
            callee_path: dep.callee_path.clone(),
        });
    }
    out
}

/// Projects one joined `LeafEntryView` into a `GoalStateEntry` enriched with receipt checker
/// identity, advisory step-calibration latency, framed hypotheses, and exact provenance labels.
pub fn goal_entry_from_leaf(
    leaf: &LeafEntryView,
    receipts: &ReceiptView,
    cal: &StepCalibration,
) -> (entry: GoalStateEntry) with Alloc
    requires has_no_hash_ordinal(ob_label_text_spec(&leaf.label))
    ensures goal_entry_provenance_wf(&entry)
    ensures entry.is_conditional == leaf.is_conditional
    ensures entry.is_body_dependent == leaf.is_body_dependent()
{
    let checker_id = match leaf.receipt_key {
        Option::Some(rk) => match receipts.get(rk) {
            Option::Some(rec) => Option::Some(rec.checker_id.clone()),
            Option::None => Option::None,
        },
        Option::None => Option::None,
    };
    let advisory_ms = match leaf.steps_spent {
        Option::Some(s) => Option::Some(cal.estimate_ms(s)),
        Option::None => Option::None,
    };
    let mut hyps: Vec<GoalHypothesis> = Vec::new();
    for i in 0usize..leaf.framed_hyps.len() {
        hyps.push(GoalHypothesis::from_framed_note(&leaf.framed_hyps[i]));
    }
    let badges = collect_leaf_badges(leaf);
    GoalStateEntry {
        owner_item: leaf.owner_item,
        label: leaf.label.clone(),
        label_digest: leaf.label_digest.copy(),
        span: leaf.span.copy(),
        source_path: leaf.source_path.clone(),
        part: leaf.part,
        leaf_kind: leaf.leaf_kind,
        status: leaf.status,
        status_label: infoview_status_label(leaf.status),
        status_token: leaf.status.as_str(),
        is_gate_eligible: status_is_counted_gate_eligible(leaf.status),
        receipt_key: leaf.receipt_key,
        checker_id,
        needs_text: leaf.needs_text.clone(),
        hypotheses: hyps,
        badges,
        is_conditional: leaf.is_conditional,
        is_body_dependent: leaf.is_body_dependent(),
        steps_spent: leaf.steps_spent,
        advisory_ms,
    }
}

/// Strips an optional `"file://"` URI scheme prefix for path matching against workspace paths.
fn strip_file_uri_scheme(uri: &str) -> (path: &str) from uri {
    match uri.strip_prefix("file://") {
        Option::Some(rest) => rest,
        Option::None => uri,
    }
}

/// Checks whether a leaf's `source_path` corresponds to editor document `file_uri`.
fn leaf_matches_file_uri(source_path: &str, file_uri: &str) -> bool {
    if source_path == file_uri {
        return true;
    }
    let norm = strip_file_uri_scheme(file_uri);
    if source_path == norm {
        return true;
    }
    if !source_path.is_empty() && norm.ends_with(source_path) {
        let diff = norm.len() - source_path.len();
        if diff == 0usize || norm.as_bytes()[diff - 1usize] == b'/' {
            return true;
        }
    }
    false
}

/// Checks at runtime that `label`'s formatted text contains zero `#k` positional ordinals,
/// matching `has_no_hash_ordinal(ob_label_text_spec(label))`.
fn check_label_no_hash_ordinal(label: &ObLabel) -> (ok: bool) with Alloc
    ensures ok ==> has_no_hash_ordinal(ob_label_text_spec(label))
{
    let mut rendered = String::new();
    match label.format_label(&mut rendered) {
        Result::Ok(()) => {}
        Result::Err(_) => return false,
    }
    let bs = rendered.as_bytes();
    if bs.len() < 2usize {
        return true;
    }
    let limit = bs.len() - 1usize;
    for i in 0usize..limit
        invariant forall k: Nat {
            (k < (i as Nat) && k + 1 < bs.view().len() && bs.view().index_at(k) == b'#')
                ==> !(b'0' <= bs.view().index_at(k + 1) && bs.view().index_at(k + 1) <= b'9')
        }
    {
        if bs[i] == b'#' && b'0' <= bs[i + 1usize] && bs[i + 1usize] <= b'9' {
            return false;
        }
    }
    true
}

/// Formats an `ObLabel` into a freshly allocated `String`.
fn format_ob_label_string(label: &ObLabel) -> (s: String) with Alloc {
    let mut out = String::new();
    let _ = label.format_label(&mut out);
    out
}

/// Formats a `Digest` to its canonical 12-hex-character prefix.
fn format_digest_short12(d: &Digest) -> (s: String) with Alloc {
    let hex = d.to_hex_string();
    String::from_str(hex.as_str().sub_slice(0usize, 12usize))
}

/// Safely renders an `InfoviewBadge` respecting `display_badge`'s length precondition.
fn render_badge_text(badge: &InfoviewBadge) -> (text: String) with Alloc {
    match badge {
        InfoviewBadge::BodyDependent { callee_path } => {
            let max_len: usize = isize::MAX.cast_unsigned();
            if callee_path.len() <= max_len - 8usize {
                badge.display_badge()
            } else {
                String::from_str("[body]")
            }
        }
        _ => badge.display_badge(),
    }
}

/// Serializes one `GoalStateEntry` into the JSON structure served by `tactile/infoview`.
fn goal_entry_to_json(entry: &GoalStateEntry) -> (val: JsonValue) with Alloc + div {
    let mut fields: Vec<(String, JsonValue)> = Vec::new();
    fields.push((
        String::from_str("ownerItem"),
        JsonValue::Uint(entry.owner_item.index() as u64),
    ));
    fields.push((
        String::from_str("label"),
        JsonValue::Str(format_ob_label_string(&entry.label)),
    ));
    fields.push((
        String::from_str("labelDigest"),
        JsonValue::Str(format_digest_short12(&entry.label_digest)),
    ));
    fields.push((
        String::from_str("sourcePath"),
        JsonValue::Str(entry.source_path.clone()),
    ));
    fields.push((
        String::from_str("line"),
        JsonValue::Uint(entry.span.line as u64),
    ));
    fields.push((
        String::from_str("col"),
        JsonValue::Uint(entry.span.col as u64),
    ));
    fields.push((
        String::from_str("len"),
        JsonValue::Uint(entry.span.len as u64),
    ));
    let part_str = match entry.part {
        ObPart::Safe => "safe",
        ObPart::Post => "post",
    };
    fields.push((
        String::from_str("part"),
        JsonValue::Str(String::from_str(part_str)),
    ));
    fields.push((
        String::from_str("leafKind"),
        JsonValue::Str(String::from_str(entry.leaf_kind.as_str())),
    ));
    fields.push((
        String::from_str("statusLabel"),
        JsonValue::Str(String::from_str(entry.status_label)),
    ));
    fields.push((
        String::from_str("statusToken"),
        JsonValue::Str(String::from_str(entry.status_token)),
    ));
    fields.push((
        String::from_str("isGateEligible"),
        JsonValue::Bool(entry.is_gate_eligible),
    ));
    let rk_json = match entry.receipt_key {
        Option::Some(rk) => JsonValue::Str(format_digest_short12(&rk.digest)),
        Option::None => JsonValue::Null,
    };
    fields.push((String::from_str("receiptKey"), rk_json));
    let cid_json = match &entry.checker_id {
        Option::Some(cid) => JsonValue::Str(cid.clone()),
        Option::None => JsonValue::Null,
    };
    fields.push((String::from_str("checkerId"), cid_json));
    fields.push((
        String::from_str("needs"),
        JsonValue::Str(entry.needs_text.clone()),
    ));

    let mut hyp_arr: Vec<JsonValue> = Vec::with_capacity(entry.hypotheses.len());
    for i in 0usize..entry.hypotheses.len() {
        let h = &entry.hypotheses[i];
        let mut hf: Vec<(String, JsonValue)> = Vec::new();
        hf.push((
            String::from_str("label"),
            match &h.label {
                Option::Some(lbl) => JsonValue::Str(lbl.clone()),
                Option::None => JsonValue::Null,
            },
        ));
        hf.push((String::from_str("text"), JsonValue::Str(h.text.clone())));
        hf.push((
            String::from_str("originLine"),
            match h.origin_line {
                Option::Some(ln) => JsonValue::Uint(ln as u64),
                Option::None => JsonValue::Null,
            },
        ));
        hf.push((String::from_str("isFramed"), JsonValue::Bool(h.is_framed)));
        hyp_arr.push(JsonValue::Object(hf));
    }
    fields.push((String::from_str("hypotheses"), JsonValue::Array(hyp_arr)));

    let mut badge_arr: Vec<JsonValue> = Vec::with_capacity(entry.badges.len());
    for i in 0usize..entry.badges.len() {
        badge_arr.push(JsonValue::Str(render_badge_text(&entry.badges[i])));
    }
    fields.push((String::from_str("badges"), JsonValue::Array(badge_arr)));
    fields.push((
        String::from_str("isConditional"),
        JsonValue::Bool(entry.is_conditional),
    ));
    fields.push((
        String::from_str("isBodyDependent"),
        JsonValue::Bool(entry.is_body_dependent),
    ));
    fields.push((
        String::from_str("stepsSpent"),
        match entry.steps_spent {
            Option::Some(s) => JsonValue::Uint(s),
            Option::None => JsonValue::Null,
        },
    ));
    fields.push((
        String::from_str("advisoryMs"),
        match entry.advisory_ms {
            Option::Some(ms) => JsonValue::Uint(ms),
            Option::None => JsonValue::Null,
        },
    ));
    JsonValue::Object(fields)
}

/// Computes the live `InfoviewSnapshot` for `file_uri` at 1-based `(line, col)` from the active
/// read-only `Queries` handle and `ServerGraph` revision.
pub fn build_infoview_snapshot(
    q: &Queries,
    rev: QueryRev,
    file_uri: &str,
    line: u32,
    col: u32,
    cal: &StepCalibration,
) -> (snap: InfoviewSnapshot) with Steps + Alloc + div
    requires line >= 1u32 && col >= 1u32
    ensures snap.rev == rev
    ensures snap.cursor.line == line && snap.cursor.col == col
    ensures infoview_snapshot_wf(&snap)
{
    let items = q.all_items();
    let mut enclosing_item: Option<ItemId> = Option::None;
    let mut best_line: u32 = 0u32;
    let mut best_col: u32 = 0u32;
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if it.span.line > 0u32 && it.span.line <= line {
            let better = it.span.line > best_line
                || (it.span.line == best_line && it.span.col <= col && it.span.col >= best_col);
            if better {
                best_line = it.span.line;
                best_col = it.span.col;
                enclosing_item = Option::Some(it.id);
            }
        }
    }

    let all_leaves = q.leaves().all_leaves();
    let receipts = q.receipts();
    let mut goals_at_cursor: Vec<GoalStateEntry> = Vec::new();
    let mut file_leaves: Vec<GoalStateEntry> = Vec::new();

    for i in 0usize..all_leaves.len()
        invariant forall g: Nat {
            g < goals_at_cursor.view().len()
                ==> goal_entry_provenance_wf(&goals_at_cursor.view().index_at(g))
        }
        invariant forall f: Nat {
            f < file_leaves.view().len()
                ==> goal_entry_provenance_wf(&file_leaves.view().index_at(f))
        }
    {
        Steps::tick(1u64);
        let leaf = &all_leaves[i];
        if leaf.is_prelude {
            continue;
        }
        if !leaf_matches_file_uri(leaf.source_path.as_str(), file_uri) {
            continue;
        }
        if !check_label_no_hash_ordinal(&leaf.label) {
            continue;
        }

        let on_cursor_line = leaf.span.line == line;
        let in_enclosing_item = match enclosing_item {
            Option::Some(eid) => leaf.owner_item == eid,
            Option::None => false,
        };
        if on_cursor_line || in_enclosing_item {
            goals_at_cursor.push(goal_entry_from_leaf(leaf, receipts, cal));
        }
        file_leaves.push(goal_entry_from_leaf(leaf, receipts, cal));
    }

    InfoviewSnapshot {
        rev,
        cursor: InfoviewCursor {
            file_uri: String::from_str(file_uri),
            line,
            col,
        },
        enclosing_item,
        goals_at_cursor,
        file_leaves,
        summary: q.leaves().summary(),
    }
}

/// Serializes an `InfoviewSnapshot` into the JSON payload of the `tactile/infoview` LSP response,
/// always emitting exact checker provenance (`statusLabel`, `statusToken`, `checkerId`, `badges`).
pub fn render_infoview_json(snap: &InfoviewSnapshot) -> (val: JsonValue) with Alloc + div
    requires infoview_snapshot_wf(snap)
    ensures true
{
    let mut cursor_fields: Vec<(String, JsonValue)> = Vec::new();
    cursor_fields.push((
        String::from_str("fileUri"),
        JsonValue::Str(snap.cursor.file_uri.clone()),
    ));
    cursor_fields.push((
        String::from_str("line"),
        JsonValue::Uint(snap.cursor.line as u64),
    ));
    cursor_fields.push((
        String::from_str("col"),
        JsonValue::Uint(snap.cursor.col as u64),
    ));

    let mut goals_arr: Vec<JsonValue> = Vec::with_capacity(snap.goals_at_cursor.len());
    for i in 0usize..snap.goals_at_cursor.len() {
        goals_arr.push(goal_entry_to_json(&snap.goals_at_cursor[i]));
    }

    let mut leaves_arr: Vec<JsonValue> = Vec::with_capacity(snap.file_leaves.len());
    for i in 0usize..snap.file_leaves.len() {
        leaves_arr.push(goal_entry_to_json(&snap.file_leaves[i]));
    }

    let mut sum_fields: Vec<(String, JsonValue)> = Vec::new();
    sum_fields.push((
        String::from_str("totalLeaves"),
        JsonValue::Uint(snap.summary.total_leaves),
    ));
    sum_fields.push((
        String::from_str("open"),
        JsonValue::Uint(snap.summary.open_count),
    ));
    sum_fields.push((
        String::from_str("unproved"),
        JsonValue::Uint(snap.summary.unproved_count),
    ));
    sum_fields.push((
        String::from_str("refuted"),
        JsonValue::Uint(snap.summary.refuted_count),
    ));
    sum_fields.push((
        String::from_str("proverOnly"),
        JsonValue::Uint(snap.summary.prover_only_count),
    ));
    sum_fields.push((
        String::from_str("residentChecked"),
        JsonValue::Uint(snap.summary.resident_checked_count),
    ));
    sum_fields.push((
        String::from_str("freshChecked"),
        JsonValue::Uint(snap.summary.fresh_checked_count),
    ));
    sum_fields.push((
        String::from_str("releaseChecked"),
        JsonValue::Uint(snap.summary.release_checked_count),
    ));
    sum_fields.push((
        String::from_str("unprovedLaws"),
        JsonValue::Uint(snap.summary.unproved_law_count),
    ));
    sum_fields.push((
        String::from_str("conditionalLaws"),
        JsonValue::Uint(snap.summary.conditional_law_count),
    ));
    sum_fields.push((
        String::from_str("bodyDepLaws"),
        JsonValue::Uint(snap.summary.body_dep_law_count),
    ));
    sum_fields.push((
        String::from_str("todoHoles"),
        JsonValue::Uint(snap.summary.todo_hole_count),
    ));

    let mut root: Vec<(String, JsonValue)> = Vec::new();
    root.push((String::from_str("rev"), JsonValue::Uint(snap.rev.raw())));
    root.push((String::from_str("cursor"), JsonValue::Object(cursor_fields)));
    root.push((
        String::from_str("enclosingItem"),
        match snap.enclosing_item {
            Option::Some(id) => JsonValue::Uint(id.index() as u64),
            Option::None => JsonValue::Null,
        },
    ));
    root.push((
        String::from_str("goalsAtCursor"),
        JsonValue::Array(goals_arr),
    ));
    root.push((String::from_str("fileLeaves"), JsonValue::Array(leaves_arr)));
    root.push((String::from_str("summary"), JsonValue::Object(sum_fields)));
    JsonValue::Object(root)
}

/// Renders an `InfoviewSnapshot` as deterministic Markdown for editor panels and hover tooltips,
/// printing exact checker provenance and framed hypothesis source lines (never bare `"verified"`).
pub fn render_infoview_markdown(snap: &InfoviewSnapshot) -> (md: String) with Alloc + div
    requires infoview_snapshot_wf(snap)
    ensures true
{
    let mut out = String::from_str("### Tactile Infoview (rev ");
    let _ = Display::fmt(&snap.rev.raw(), &mut out);
    out.push_str(")\n\nCursor: `");
    out.push_str(snap.cursor.file_uri.as_str());
    out.push(':');
    let _ = Display::fmt(&snap.cursor.line, &mut out);
    out.push(':');
    let _ = Display::fmt(&snap.cursor.col, &mut out);
    out.push_str("`\n\n#### Goals at Cursor (");
    let _ = Display::fmt(&snap.goals_at_cursor.len(), &mut out);
    out.push_str(")\n");

    if snap.goals_at_cursor.len() == 0usize {
        out.push_str("_No proof obligations at cursor._\n");
    } else {
        for i in 0usize..snap.goals_at_cursor.len() {
            let g = &snap.goals_at_cursor[i];
            out.push_str("- **");
            let _ = g.label.format_label(&mut out);
            out.push_str("** — `");
            out.push_str(g.status_label);
            out.push('`');
            for bi in 0usize..g.badges.len() {
                out.push(' ');
                let btxt = render_badge_text(&g.badges[bi]);
                out.push_str(btxt.as_str());
            }
            out.push('\n');
            if let Option::Some(cid) = &g.checker_id {
                out.push_str("  - checker: `");
                out.push_str(cid.as_str());
                out.push_str("`\n");
            }
            if let Option::Some(steps) = g.steps_spent {
                out.push_str("  - steps: ");
                let _ = Display::fmt(&steps, &mut out);
                if let Option::Some(ms) = g.advisory_ms {
                    out.push_str(" (~");
                    let _ = Display::fmt(&ms, &mut out);
                    out.push_str(" ms)");
                }
                out.push('\n');
            }
            if g.hypotheses.len() > 0usize {
                out.push_str("  - hypotheses:\n");
                for hi in 0usize..g.hypotheses.len() {
                    let h = &g.hypotheses[hi];
                    out.push_str("    - ");
                    if let Option::Some(lbl) = &h.label {
                        out.push_str(lbl.as_str());
                        out.push_str(": ");
                    }
                    out.push('`');
                    out.push_str(h.text.as_str());
                    out.push('`');
                    if h.is_framed {
                        out.push_str(" (framed");
                        if let Option::Some(ln) = h.origin_line {
                            out.push_str(", line ");
                            let _ = Display::fmt(&ln, &mut out);
                        }
                        out.push(')');
                    }
                    out.push('\n');
                }
            }
            out.push_str("  - needs: `");
            out.push_str(g.needs_text.as_str());
            out.push_str("`\n");
        }
    }

    out.push_str("\n#### File Leaves (");
    let _ = Display::fmt(&snap.file_leaves.len(), &mut out);
    out.push_str(")\n");
    for i in 0usize..snap.file_leaves.len() {
        let leaf = &snap.file_leaves[i];
        out.push_str("- `");
        out.push_str(leaf.source_path.as_str());
        out.push(':');
        let _ = Display::fmt(&leaf.span.line, &mut out);
        out.push(':');
        let _ = Display::fmt(&leaf.span.col, &mut out);
        out.push_str("` `");
        let _ = leaf.label.format_label(&mut out);
        out.push_str("` [");
        out.push_str(leaf.status_label);
        out.push(']');
        for bi in 0usize..leaf.badges.len() {
            out.push(' ');
            let btxt = render_badge_text(&leaf.badges[bi]);
            out.push_str(btxt.as_str());
        }
        out.push_str(" — `");
        out.push_str(leaf.needs_text.as_str());
        out.push_str("`\n");
    }

    out.push_str("\n#### Summary\n");
    out.push_str("- total: ");
    let _ = Display::fmt(&snap.summary.total_leaves, &mut out);
    out.push_str(", open: ");
    let _ = Display::fmt(&snap.summary.open_count, &mut out);
    out.push_str(", unproved: ");
    let _ = Display::fmt(&snap.summary.unproved_count, &mut out);
    out.push_str(", refuted: ");
    let _ = Display::fmt(&snap.summary.refuted_count, &mut out);
    out.push_str("\n- prover, unchecked: ");
    let _ = Display::fmt(&snap.summary.prover_only_count, &mut out);
    out.push_str(", learn-lean, resident: ");
    let _ = Display::fmt(&snap.summary.resident_checked_count, &mut out);
    out.push_str(", fresh: ");
    let _ = Display::fmt(&snap.summary.fresh_checked_count, &mut out);
    out.push_str(", release: all three: ");
    let _ = Display::fmt(&snap.summary.release_checked_count, &mut out);
    out.push_str("\n- unproved_laws: ");
    let _ = Display::fmt(&snap.summary.unproved_law_count, &mut out);
    out.push_str(", conditional: ");
    let _ = Display::fmt(&snap.summary.conditional_law_count, &mut out);
    out.push_str(", body_dep: ");
    let _ = Display::fmt(&snap.summary.body_dep_law_count, &mut out);
    out.push_str(", todo: ");
    let _ = Display::fmt(&snap.summary.todo_hole_count, &mut out);
    out.push('\n');
    out
}

// ---- Provenance & Gate-Discipline Laws --------------------------------------------------------------

/// `infoview_status_label` NEVER emits bare `"verified"` for any `LeafCheckerStatus`.
#[simp]
pub law infoview_status_label_never_verified(st: LeafCheckerStatus)
    ensures infoview_status_label(st) != "verified"
        && !infoview_status_label(st).is_empty()
    by crush([infoview_status_label]);

/// Untrusted tactic worker results (`Prover`) are ALWAYS explicitly labelled `"prover, unchecked"`
/// and NEVER eligible for counted gates.
#[simp]
pub law prover_status_always_unchecked_and_non_gate()
    ensures infoview_status_label(LeafCheckerStatus::Prover) == "prover, unchecked"
        && !status_is_counted_gate_eligible(LeafCheckerStatus::Prover)
    by crush([infoview_status_label, status_is_counted_gate_eligible, LeafCheckerStatus::satisfies_gate]);

/// Edit-loop resident server status (`LearnLeanResident`) is ALWAYS labelled `"learn-lean, resident"`
/// and NEVER eligible for counted per-commit/nightly/release gates.
#[simp]
pub law resident_status_always_labelled_and_non_gate()
    ensures infoview_status_label(LeafCheckerStatus::LearnLeanResident) == "learn-lean, resident"
        && !status_is_counted_gate_eligible(LeafCheckerStatus::LearnLeanResident)
    by crush([infoview_status_label, status_is_counted_gate_eligible, LeafCheckerStatus::satisfies_gate]);

/// Release status is ALWAYS labelled `"release: all three"` and satisfies counted gates.
#[simp]
pub law release_status_names_all_three_checkers()
    ensures infoview_status_label(LeafCheckerStatus::Release) == "release: all three"
        && status_is_counted_gate_eligible(LeafCheckerStatus::Release)
    by crush([infoview_status_label, status_is_counted_gate_eligible, LeafCheckerStatus::satisfies_gate]);
