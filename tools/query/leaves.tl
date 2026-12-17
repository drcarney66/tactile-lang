//! Stable, versioned read-only view of proof obligations and law leaves joined with checker
//! receipts (`tools/query/leaves.tl`).
//!
//! Part of the L9 `[api]` `tools/query` crate:
//! - Sits strictly in the **stable, versioned** tier (`LEAF_VIEW_VERSION = 1.0`,
//!   `StabilityTier::StableVersioned`).
//! - Joins `compiler::query::model::ModelView` (`ObTable` + `GhostUnitView`s) with
//!   `tools::query::receipts::ReceiptView` so every obligation and law leaf reports its exact
//!   outcome or last-vouching checker (`open`, `unproved`, `refuted`, `prover`, `learn-lean`,
//!   `learn-lean, resident`, `lean`, `nanoda`, `release` — never bare `"verified"`).
//! - Enforces zero `#k` positional ordinals on every `ObLabel` and refuses `#k` in `--only`
//!   selectors.
//! - Surfaces `unproved_law_count` (`unproved_laws` ratchet), conditional-law markers
//!   (`[conditional]`), body-dependent unit markers (`[f::body]`), and `todo` holes for
//!   `tools/policy`, `tools/lsp` infoview, and `tlc --leaves`.

use crate::receipts::ReceiptView;
use compiler::driver::leaves::{
    BodyDepTag, DriverLeafRow, FramedHypNote, LeafCheckerStatus, LeavesFilter,
};
use compiler::front::proof_types::LeafKind;
use compiler::query::hir::{ItemId, StabilityTier, ViewVersion};
use compiler::query::model::{ModelView, ObPart, ObStatus};
use door::types::{
    Digest, FunId, ObKind, ObLabel, SourceSpan, has_no_hash_ordinal, ob_label_text_spec,
};
use kernel::receipts::GateKind;
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u64, usize};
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
use std::effect::Steps;
use std::fmt::Display;
use std::tools::store::ObjectKey;
use tactics_api::attrs::simp;
use term::names::Name;

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `LeafView` (`1.0`).
pub const LEAF_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Joined Leaf Entry & Aggregate Summary Views ----------------------------------------------------

/// One build-level proof obligation or `law` leaf joined with its checker receipt.
pub struct LeafEntryView {
    /// Stable HIR `ItemId` of the owning function, law, or struct item.
    pub owner_item: ItemId,
    /// Optional Core₀ `FunId` when this leaf belongs to an exec function's proof model.
    pub owner_fun: Option<FunId>,
    /// True when this leaf represents a user `law` or `#[rule]` theorem (counted by `unproved_laws`).
    pub is_law_unit: bool,
    /// Obligation partition (`ObsSafe` vs `ObsPost`).
    pub part: ObPart,
    /// Workspace-relative source file path (`path:line:col`).
    pub source_path: String,
    /// Source span disambiguating unlabelled sites (`path:line:col`).
    pub span: SourceSpan,
    /// Stable anchor-based obligation label `<scope>.<kind>[.<clause>][(<anchor>)]` (zero `#k`).
    pub label: ObLabel,
    /// Canonical BLAKE3 digest of `label`.
    pub label_digest: Digest,
    /// Leaf category (`Tactic`, `Deferred`, `Requires`, `Auto`, `SpecWf`, `Todo`, `BodyDep`).
    pub leaf_kind: LeafKind,
    /// Exact outcome or last-vouching checker (never bare `"verified"`).
    pub status: LeafCheckerStatus,
    /// Optional store key of the `ObjectKind::Receipt` vouching for `status`.
    pub receipt_key: Option<ObjectKey>,
    /// Delaborated source-syntax formula printed in the `needs` column.
    pub needs_text: String,
    /// Framed hypotheses active at this site with originating source line numbers.
    pub framed_hyps: Vec<FramedHypNote>,
    /// Non-empty iff this leaf belongs to an explicitly `[f::body]`-dependent law unit.
    pub body_deps: Vec<BodyDepTag>,
    /// True iff this law's transitive proof closure reaches at least one open obligation (`[conditional]`).
    pub is_conditional: bool,
    /// True iff this leaf belongs to the `std` prelude (skipped by default in `tlc --leaves`).
    pub is_prelude: bool,
    /// Deterministic `Steps` spent on the most recent proof attempt (`Option::None` if never run).
    pub steps_spent: Option<u64>,
}

impl Drop for LeafEntryView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LeafEntryView {
            owner_item: _,
            owner_fun: _,
            is_law_unit: _,
            part: _,
            source_path,
            span: _,
            label,
            label_digest: _,
            leaf_kind: _,
            status: _,
            receipt_key: _,
            needs_text,
            framed_hyps,
            body_deps,
            is_conditional: _,
            is_prelude: _,
            steps_spent: _,
        } = self;
        let _ = (source_path, label, needs_text, framed_hyps, body_deps);
    }
}

impl LeafEntryView {
    /// Whether this leaf belongs to an explicitly `[f::body]`-dependent unit.
    pub open(pub) fn is_body_dependent(&self) -> (b: bool)
        ensures b <==> (self.body_deps.len() > 0usize)
    {
        self.body_deps.len() > 0usize
    }

    /// Whether this leaf is closed by at least an untrusted tactic worker (`Prover` or any checker).
    pub open(pub) fn is_closed(&self) -> (closed: bool)
        ensures closed <==> (self.status.rank() >= 3u8)
    {
        self.status.rank() >= 3u8
    }

    /// Whether this leaf satisfies `gate` (`PerCommit`/`Nightly` reject `LearnLeanResident` and `Prover`).
    pub open(pub) fn satisfies_gate(&self, gate: GateKind) -> (ok: bool)
        ensures ok <==> self.status.satisfies_gate(gate)
    {
        self.status.satisfies_gate(gate)
    }

    /// Projects `self` to a printable `compiler::driver::leaves::DriverLeafRow` for `tlc --leaves`.
    pub fn to_driver_row(&self) -> (row: DriverLeafRow) with Alloc
        ensures row.span == self.span
            && row.status == self.status
            && row.is_conditional == self.is_conditional
            && row.is_prelude == self.is_prelude
    {
        let mut framed_hyps: Vec<FramedHypNote> = Vec::with_capacity(self.framed_hyps.len());
        let mut i: usize = 0usize;
        while i < self.framed_hyps.len()
            invariant i <= self.framed_hyps.len() && framed_hyps.len() == i
            decreases self.framed_hyps.len() - i
        {
            let h = &self.framed_hyps[i];
            framed_hyps.push(FramedHypNote {
                clause_text: h.clause_text.clone(),
                origin_line: h.origin_line,
            });
            i += 1usize;
        }
        let mut body_deps: Vec<BodyDepTag> = Vec::with_capacity(self.body_deps.len());
        let mut j: usize = 0usize;
        while j < self.body_deps.len()
            invariant j <= self.body_deps.len() && body_deps.len() == j
            decreases self.body_deps.len() - j
        {
            let b = &self.body_deps[j];
            body_deps.push(BodyDepTag {
                callee_path: b.callee_path.clone(),
                callee_fun_id: b.callee_fun_id,
                impl_hash: b.impl_hash.copy(),
            });
            j += 1usize;
        }
        DriverLeafRow {
            path: self.source_path.clone(),
            span: self.span.copy(),
            label: self.label.clone(),
            leaf_kind: self.leaf_kind.copy(),
            status: self.status.copy(),
            needs: self.needs_text.clone(),
            framed_hyps,
            body_deps,
            is_conditional: self.is_conditional,
            steps_spent: self.steps_spent.copy(),
            is_prelude: self.is_prelude,
        }
    }
}

/// Aggregate proof-leaf counters across a crate or workspace.
pub struct LeavesSummaryView {
    /// Total leaves (excluding prelude unless included).
    pub total_leaves: u64,
    /// Unproved / open leaves (`Open`).
    pub open_count: u64,
    /// Prover-failed leaves (`Unproved`).
    pub unproved_count: u64,
    /// Concrete counterexample failures (`Refuted`).
    pub refuted_count: u64,
    /// Prover-closed leaves awaiting external kernel admission (`Prover`).
    pub prover_only_count: u64,
    /// Edit-loop resident-server checked leaves (`LearnLeanResident`, non-gate).
    pub resident_checked_count: u64,
    /// Fresh-process kernel checked leaves (`LearnLean`, `Lean`, `Nanoda`).
    pub fresh_checked_count: u64,
    /// Cold 3-checker release-certified leaves (`Release`).
    pub release_checked_count: u64,
    /// Unclosed user `law` units (`unproved_laws` ratchet metric).
    pub unproved_law_count: u64,
    /// Conditional laws reaching an open obligation (`[conditional]`).
    pub conditional_law_count: u64,
    /// Explicitly `[f::body]`-dependent laws.
    pub body_dep_law_count: u64,
    /// Open `todo` skeleton holes.
    pub todo_hole_count: u64,
}

impl Copy for LeavesSummaryView {
    open(pub) fn copy(&self) -> (r: LeavesSummaryView)
        ensures r == *self
    {
        LeavesSummaryView {
            total_leaves: self.total_leaves,
            open_count: self.open_count,
            unproved_count: self.unproved_count,
            refuted_count: self.refuted_count,
            prover_only_count: self.prover_only_count,
            resident_checked_count: self.resident_checked_count,
            fresh_checked_count: self.fresh_checked_count,
            release_checked_count: self.release_checked_count,
            unproved_law_count: self.unproved_law_count,
            conditional_law_count: self.conditional_law_count,
            body_dep_law_count: self.body_dep_law_count,
            todo_hole_count: self.todo_hole_count,
        }
    }
}

impl Clone for LeavesSummaryView {
    open(pub) fn clone(&self) -> (c: LeavesSummaryView)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: zero `#k` positional ordinals appear in any `ObLabel` of `entries`.
pub open(pub) ghost fn leaf_entries_no_hash_ordinals_spec(entries: Seq<LeafEntryView>) -> Prop {
    forall i: Nat {
        i < entries.len() ==> has_no_hash_ordinal(ob_label_text_spec(&entries.index_at(i).label))
    }
}

/// Ghost predicate: no leaf entry in `entries` ever prints bare `"verified"`.
pub open(pub) ghost fn leaf_entries_never_bare_verified_spec(entries: Seq<LeafEntryView>) -> Prop {
    forall i: Nat {
        i < entries.len() ==> (
            !entries.index_at(i).status.as_str().is_empty()
                && entries.index_at(i).status.as_str() != "verified"
        )
    }
}

/// Ghost recursive count of non-prelude unclosed `law` units in `entries` (`unproved_laws` metric).
pub open(pub) ghost fn unproved_law_entries_count_spec(entries: Seq<LeafEntryView>) -> Nat
    decreases entries.len()
{
    if entries.len() == 0 {
        0
    } else {
        let rest = unproved_law_entries_count_spec(entries.subrange(1, entries.len()));
        let head = entries.index_at(0);
        if !head.is_prelude && head.is_law_unit && !head.is_closed() {
            rest + 1
        } else {
            rest
        }
    }
}

// ---- Private Helpers for Label Validation, Filtering, Sorting & Model Joining -----------------------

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

fn ob_label_is_hash_ordinal_free(label: &ObLabel) -> (ok: bool) with Alloc
    ensures ok ==> has_no_hash_ordinal(ob_label_text_spec(label))
{
    let mut buf = String::new();
    match label.format_label(&mut buf) {
        Result::Ok(()) => bytes_have_no_hash_ordinal(buf.as_bytes()),
        Result::Err(_) => false,
    }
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
        let mut matched: bool = true;
        let mut j: usize = 0usize;
        while j < needle.len()
            invariant j <= needle.len()
            decreases needle.len() - j
        {
            if haystack[start + j] != needle[j] {
                matched = false;
                break;
            }
            j += 1usize;
        }
        if matched {
            return true;
        }
        start += 1usize;
    }
    false
}

fn bytes_starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
    if prefix.len() > haystack.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < prefix.len()
        invariant i <= prefix.len()
        decreases prefix.len() - i
    {
        if haystack[i] != prefix[i] {
            return false;
        }
        i += 1usize;
    }
    true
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

fn format_loc_coord(path: &str, span: SourceSpan) -> (s: String) with Alloc {
    let mut s = String::from_str(path);
    s.push(':');
    let _ = Display::fmt(&span.line, &mut s);
    s.push(':');
    let _ = Display::fmt(&span.col, &mut s);
    s
}

fn ob_status_to_checker_status(st: ObStatus) -> (out: LeafCheckerStatus)
    ensures !out.as_str().is_empty() && out.as_str() != "verified"
{
    match st {
        ObStatus::Open => LeafCheckerStatus::Open,
        ObStatus::Unproved => LeafCheckerStatus::Unproved,
        ObStatus::Refuted => LeafCheckerStatus::Refuted,
        ObStatus::Prover => LeafCheckerStatus::Prover,
        ObStatus::LearnLean => LeafCheckerStatus::LearnLean,
        ObStatus::LearnLeanResident => LeafCheckerStatus::LearnLeanResident,
        ObStatus::Lean => LeafCheckerStatus::Lean,
        ObStatus::Nanoda => LeafCheckerStatus::Nanoda,
        ObStatus::Release => LeafCheckerStatus::Release,
    }
}

fn ob_kind_to_leaf_kind(kind: ObKind, is_body_dep: bool) -> LeafKind {
    if is_body_dep {
        return LeafKind::BodyDependentLaw;
    }
    match kind {
        ObKind::Requires => LeafKind::CallRequires,
        ObKind::SpecWf => LeafKind::SpecWfObligation,
        ObKind::Unreachable => LeafKind::UnreachableSite,
        _ => LeafKind::AutoClause,
    }
}

fn find_best_receipt_key(receipts: &ReceiptView, unit_key: Digest) -> Option<ObjectKey> {
    let all = receipts.all_receipts();
    let mut best_key: Option<ObjectKey> = Option::None;
    let mut best_rank: u8 = 0u8;
    let mut i: usize = 0usize;
    while i < all.len()
        invariant i <= all.len()
        decreases all.len() - i
    {
        let r = &all[i];
        if r.unit_key == unit_key {
            let rk = r.to_leaf_status().rank();
            if best_key.is_none() || rk > best_rank {
                best_rank = rk;
                best_key = Option::Some(r.receipt_key);
            }
        }
        i += 1usize;
    }
    best_key
}

fn join_status_with_receipts(
    model_status: ObStatus,
    unit_key: Digest,
    receipts: &ReceiptView,
) -> (res: (LeafCheckerStatus, Option<ObjectKey>))
    ensures !res.0.as_str().is_empty() && res.0.as_str() != "verified"
{
    let base = ob_status_to_checker_status(model_status);
    let r_key = find_best_receipt_key(receipts, unit_key);
    match r_key {
        Option::Some(k) => {
            let r_st = receipts.best_status_for_unit(unit_key);
            if r_st.rank() >= base.rank() {
                (r_st, Option::Some(k))
            } else {
                (base, Option::Some(k))
            }
        }
        Option::None => (base, Option::None),
    }
}

fn cmp_leaf_entry_order(a: &LeafEntryView, b: &LeafEntryView) -> Ordering with Alloc {
    match cmp_bytes_lex(a.source_path.as_bytes(), b.source_path.as_bytes()) {
        Ordering::Equal => {
            if a.span.line < b.span.line {
                Ordering::Less
            } else if a.span.line > b.span.line {
                Ordering::Greater
            } else if a.span.col < b.span.col {
                Ordering::Less
            } else if a.span.col > b.span.col {
                Ordering::Greater
            } else {
                let mut sa = String::new();
                let mut sb = String::new();
                let _ = a.label.format_label(&mut sa);
                let _ = b.label.format_label(&mut sb);
                cmp_bytes_lex(sa.as_bytes(), sb.as_bytes())
            }
        }
        non_eq => non_eq,
    }
}

fn compute_leaves_summary(entries: &[LeafEntryView]) -> (s: LeavesSummaryView)
    ensures (s.unproved_law_count as Nat) == unproved_law_entries_count_spec(entries.view())
{
    let mut total_leaves: u64 = 0u64;
    let mut open_count: u64 = 0u64;
    let mut unproved_count: u64 = 0u64;
    let mut refuted_count: u64 = 0u64;
    let mut prover_only_count: u64 = 0u64;
    let mut resident_checked_count: u64 = 0u64;
    let mut fresh_checked_count: u64 = 0u64;
    let mut release_checked_count: u64 = 0u64;
    let mut unproved_law_count: u64 = 0u64;
    let mut conditional_law_count: u64 = 0u64;
    let mut body_dep_law_count: u64 = 0u64;
    let mut todo_hole_count: u64 = 0u64;
    let mut i: usize = entries.len();
    while i > 0usize
        invariant i <= entries.len()
        invariant (unproved_law_count as Nat)
            == unproved_law_entries_count_spec(entries.view().subrange(i as Nat, entries.view().len()))
        decreases i
    {
        i -= 1usize;
        let e = &entries[i];
        if !e.is_prelude {
            total_leaves = total_leaves.saturating_add(1u64);
            match e.status {
                LeafCheckerStatus::Open => {
                    open_count = open_count.saturating_add(1u64);
                }
                LeafCheckerStatus::Unproved => {
                    unproved_count = unproved_count.saturating_add(1u64);
                }
                LeafCheckerStatus::Refuted => {
                    refuted_count = refuted_count.saturating_add(1u64);
                }
                LeafCheckerStatus::Prover => {
                    prover_only_count = prover_only_count.saturating_add(1u64);
                }
                LeafCheckerStatus::LearnLeanResident => {
                    resident_checked_count = resident_checked_count.saturating_add(1u64);
                }
                LeafCheckerStatus::LearnLean
                | LeafCheckerStatus::Lean
                | LeafCheckerStatus::Nanoda => {
                    fresh_checked_count = fresh_checked_count.saturating_add(1u64);
                }
                LeafCheckerStatus::Release => {
                    release_checked_count = release_checked_count.saturating_add(1u64);
                }
            }
            if e.is_law_unit && !e.is_closed() {
                unproved_law_count = unproved_law_count + 1u64;
            }
            if e.is_conditional {
                conditional_law_count = conditional_law_count.saturating_add(1u64);
            }
            if e.is_body_dependent() {
                body_dep_law_count = body_dep_law_count.saturating_add(1u64);
            }
            if e.leaf_kind == LeafKind::TodoHole {
                todo_hole_count = todo_hole_count.saturating_add(1u64);
            }
        }
    }
    LeavesSummaryView {
        total_leaves,
        open_count,
        unproved_count,
        refuted_count,
        prover_only_count,
        resident_checked_count,
        fresh_checked_count,
        release_checked_count,
        unproved_law_count,
        conditional_law_count,
        body_dep_law_count,
        todo_hole_count,
    }
}

// ---- `LeafView` (Stable, Versioned Read-Only Leaves Facade) -----------------------------------------

/// Stable, versioned read-only view of proof obligations and law leaves joined with checker
/// receipts.
pub struct LeafView {
    version: ViewVersion,
    leaves: Vec<LeafEntryView>,
    summary: LeavesSummaryView,
}

impl Drop for LeafView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LeafView { version: _, leaves, summary: _ } = self;
        let _ = leaves;
    }
}

impl LeafView {
    /// Constructs an empty `LeafView` at `LEAF_VIEW_VERSION`.
    pub fn empty() -> (v: LeafView)
        ensures v.stability_tier().is_stable()
            && v.version() == LEAF_VIEW_VERSION
            && v.all_leaves().len() == 0usize
            && v.unproved_law_count() == 0u64
    {
        LeafView {
            version: LEAF_VIEW_VERSION,
            leaves: Vec::new(),
            summary: LeavesSummaryView {
                total_leaves: 0u64,
                open_count: 0u64,
                unproved_count: 0u64,
                refuted_count: 0u64,
                prover_only_count: 0u64,
                resident_checked_count: 0u64,
                fresh_checked_count: 0u64,
                release_checked_count: 0u64,
                unproved_law_count: 0u64,
                conditional_law_count: 0u64,
                body_dep_law_count: 0u64,
                todo_hole_count: 0u64,
            },
        }
    }

    /// Stability tier of `LeafView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `LeafView` instance (currently `LEAF_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Read-only slice of all proof leaves in deterministic `(source_path, line, col, label)` order.
    pub fn all_leaves(&self) -> (ls: &[LeafEntryView])
        ensures true
    {
        self.leaves.as_slice()
    }

    /// Collects all proof leaves owned by stable item `item`.
    pub fn leaves_for_item(&self, item: ItemId) -> (ls: Vec<&LeafEntryView>) with Alloc
        ensures ls.len() <= self.all_leaves().len()
    {
        let mut out: Vec<&LeafEntryView> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.leaves.len()
            invariant i <= self.leaves.len() && out.len() <= i
            decreases self.leaves.len() - i
        {
            if self.leaves[i].owner_item == item {
                out.push(&self.leaves[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Looks up a single leaf by its canonical `ObLabel` BLAKE3 digest.
    pub fn get_by_label_digest(&self, digest: Digest) -> (leaf: Option<&LeafEntryView>)
        ensures match leaf {
            Option::Some(v) => v.label_digest == digest,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.leaves.len()
            invariant i <= self.leaves.len()
            decreases self.leaves.len() - i
        {
            if self.leaves[i].label_digest == digest {
                return Option::Some(&self.leaves[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Filters leaves according to `filter`; refuses any `--only` selector containing `#k`
    /// positional ordinals with an explicit error message.
    pub fn filter(&self, filter: &LeavesFilter) -> (res: Result<Vec<&LeafEntryView>, String>) with Alloc
        ensures match &res {
            Result::Ok(v) => v.len() <= self.all_leaves().len(),
            Result::Err(_) => true,
        }
    {
        if let Option::Some(sel) = &filter.only_selector {
            if !bytes_have_no_hash_ordinal(sel.as_bytes()) {
                return Result::Err(String::from_str(
                    "positional `#k` ordinals are forbidden in `--only` selectors; specify a stable `<ObLabel>` or `path:line:col`",
                ));
            }
        }
        let mut out: Vec<&LeafEntryView> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.leaves.len()
            invariant i <= self.leaves.len() && out.len() <= i
            decreases self.leaves.len() - i
        {
            let e = &self.leaves[i];
            let mut keep: bool = true;
            if e.is_prelude && !filter.include_prelude {
                keep = false;
            }
            if keep && filter.open_only && e.is_closed() {
                keep = false;
            }
            if keep && (filter.target_filter.is_some() || filter.only_selector.is_some()) {
                let mut lbl_text = String::new();
                let _ = e.label.format_label(&mut lbl_text);
                if let Option::Some(tf) = &filter.target_filter {
                    let tf_bytes = tf.as_bytes();
                    if !bytes_contains(e.source_path.as_bytes(), tf_bytes)
                        && !bytes_contains(lbl_text.as_bytes(), tf_bytes)
                    {
                        keep = false;
                    }
                }
                if keep {
                    if let Option::Some(sel) = &filter.only_selector {
                        let coord = format_loc_coord(e.source_path.as_str(), e.span);
                        if lbl_text.as_str() != sel.as_str() && coord.as_str() != sel.as_str() {
                            keep = false;
                        }
                    }
                }
            }
            if keep {
                out.push(e);
            }
            i += 1usize;
        }
        Result::Ok(out)
    }

    /// Returns the precomputed aggregate leaf summary for this view.
    pub fn summary(&self) -> (s: LeavesSummaryView)
        ensures true
    {
        self.summary
    }

    /// Count of non-prelude unclosed user `law` units (`unproved_laws` ratchet metric).
    pub fn unproved_law_count(&self) -> (n: u64)
        ensures n == self.summary().unproved_law_count
    {
        self.summary.unproved_law_count
    }

    /// Whether every non-prelude leaf in `self` satisfies `gate` (`PerCommit`, `Nightly`, `Release`).
    pub fn all_satisfy_gate(&self, gate: GateKind) -> (ok: bool)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.leaves.len()
            invariant i <= self.leaves.len()
            decreases self.leaves.len() - i
        {
            let e = &self.leaves[i];
            if !e.is_prelude && !e.satisfies_gate(gate) {
                return false;
            }
            i += 1usize;
        }
        true
    }

    /// Builds a stable read-only `LeafView` by joining `model`'s `ObTable` and `GhostUnitView`s
    /// with `receipts` so every leaf carries its exact checker-attributed status.
    pub fn from_model_and_receipts(
        model: &ModelView,
        receipts: &ReceiptView,
    ) -> (view: LeafView) with Alloc + Steps
        ensures view.stability_tier().is_stable()
        ensures view.version() == LEAF_VIEW_VERSION
        ensures leaf_entries_no_hash_ordinals_spec(view.all_leaves().view())
        ensures leaf_entries_never_bare_verified_spec(view.all_leaves().view())
        ensures (view.unproved_law_count() as Nat)
            == unproved_law_entries_count_spec(view.all_leaves().view())
    {
        let mut leaves: Vec<LeafEntryView> = Vec::new();
        let obs = model.obligations().entries();
        let mut i: usize = 0usize;
        while i < obs.len()
            invariant i <= obs.len()
            invariant leaf_entries_no_hash_ordinals_spec(leaves.view())
            invariant leaf_entries_never_bare_verified_spec(leaves.view())
            decreases obs.len() - i
        {
            Steps::tick(1u64);
            let ob = &obs[i];
            if ob_label_is_hash_ordinal_free(&ob.label) {
                let (status, receipt_key) =
                    join_status_with_receipts(ob.status, ob.label_digest, receipts);
                let is_law_unit = match model.ghost_unit_for_item(ob.owner_item) {
                    Option::Some(gu) => gu.needs_proof_goal,
                    Option::None => false,
                };
                let raw_bdeps = model.body_deps_of(ob.owner_item);
                let mut body_deps: Vec<BodyDepTag> = Vec::with_capacity(raw_bdeps.len());
                let mut bi: usize = 0usize;
                while bi < raw_bdeps.len()
                    invariant bi <= raw_bdeps.len()
                    decreases raw_bdeps.len() - bi
                {
                    let bd = &raw_bdeps[bi];
                    let mut cpath = String::from_str("item:");
                    let _ = Display::fmt(&bd.target_item.0, &mut cpath);
                    body_deps.push(BodyDepTag {
                        callee_path: cpath,
                        callee_fun_id: FunId(bd.target_item.0 as u64),
                        impl_hash: bd.target_impl_hash.copy(),
                    });
                    bi += 1usize;
                }
                let src_bytes = ob.source_path.as_bytes();
                let is_prelude = bytes_starts_with(src_bytes, b"std/")
                    || bytes_starts_with(src_bytes, b"std/")
                    || bytes_starts_with(src_bytes, b"tl/std/");
                let steps_spent = if ob.steps_spent > 0u64 {
                    Option::Some(ob.steps_spent)
                } else {
                    Option::None
                };
                let leaf_kind = ob_kind_to_leaf_kind(ob.label.kind, ob.is_body_dependent);
                leaves.push(LeafEntryView {
                    owner_item: ob.owner_item,
                    owner_fun: ob.owner_fun.copy(),
                    is_law_unit,
                    part: ob.part.copy(),
                    source_path: ob.source_path.clone(),
                    span: ob.span.copy(),
                    label: ob.label.clone(),
                    label_digest: ob.label_digest.copy(),
                    leaf_kind,
                    status,
                    receipt_key,
                    needs_text: ob.needs_text.clone(),
                    framed_hyps: Vec::new(),
                    body_deps,
                    is_conditional: ob.is_conditional,
                    is_prelude,
                    steps_spent,
                });
            }
            i += 1usize;
        }
        // Include any proof-bearing ghost law units not already represented in `ObTable`.
        let ghost_units = model.ghost_units();
        let mut g_idx: usize = 0usize;
        while g_idx < ghost_units.len()
            invariant g_idx <= ghost_units.len()
            invariant leaf_entries_no_hash_ordinals_spec(leaves.view())
            invariant leaf_entries_never_bare_verified_spec(leaves.view())
            decreases ghost_units.len() - g_idx
        {
            Steps::tick(1u64);
            let gu = &ghost_units[g_idx];
            if gu.needs_proof_goal {
                let mut already_present: bool = false;
                let mut li: usize = 0usize;
                while li < leaves.len()
                    invariant li <= leaves.len()
                    decreases leaves.len() - li
                {
                    if leaves[li].owner_item == gu.item_id {
                        already_present = true;
                        break;
                    }
                    li += 1usize;
                }
                if !already_present {
                    let mut scope: Vec<Name> = Vec::new();
                    scope.push(gu.name.clone());
                    let lbl = ObLabel::new(scope, ObKind::Ensures, String::new());
                    if ob_label_is_hash_ordinal_free(&lbl) {
                        let (status, receipt_key) =
                            join_status_with_receipts(gu.status, gu.decl_hash.0, receipts);
                        let raw_bdeps = model.body_deps_of(gu.item_id);
                        let mut body_deps: Vec<BodyDepTag> = Vec::with_capacity(raw_bdeps.len());
                        let mut bi: usize = 0usize;
                        while bi < raw_bdeps.len()
                            invariant bi <= raw_bdeps.len()
                            decreases raw_bdeps.len() - bi
                        {
                            let bd = &raw_bdeps[bi];
                            let mut cpath = String::from_str("item:");
                            let _ = Display::fmt(&bd.target_item.0, &mut cpath);
                            body_deps.push(BodyDepTag {
                                callee_path: cpath,
                                callee_fun_id: FunId(bd.target_item.0 as u64),
                                impl_hash: bd.target_impl_hash.copy(),
                            });
                            bi += 1usize;
                        }
                        let leaf_kind = if gu.is_body_dependent {
                            LeafKind::BodyDependentLaw
                        } else {
                            LeafKind::AutoClause
                        };
                        leaves.push(LeafEntryView {
                            owner_item: gu.item_id,
                            owner_fun: Option::None,
                            is_law_unit: true,
                            part: ObPart::Post,
                            source_path: String::new(),
                            span: SourceSpan {
                                file: Digest::ZERO,
                                line: 0u32,
                                col: 0u32,
                                len: 0u32,
                            },
                            label: lbl,
                            label_digest: gu.decl_hash.0.copy(),
                            leaf_kind,
                            status,
                            receipt_key,
                            needs_text: String::new(),
                            framed_hyps: Vec::new(),
                            body_deps,
                            is_conditional: gu.is_conditional,
                            is_prelude: false,
                            steps_spent: Option::None,
                        });
                    }
                }
            }
            g_idx += 1usize;
        }
        // Sort deterministically by `(source_path, line, col, label)`.
        let n = leaves.len();
        let mut si: usize = 1usize;
        while si < n
            invariant leaves.len() == n
            invariant leaf_entries_no_hash_ordinals_spec(leaves.view())
            invariant leaf_entries_never_bare_verified_spec(leaves.view())
            decreases n - si
        {
            let mut sj: usize = si;
            while sj > 0usize
                invariant sj <= si
                invariant leaves.len() == n
                invariant leaf_entries_no_hash_ordinals_spec(leaves.view())
                invariant leaf_entries_never_bare_verified_spec(leaves.view())
                decreases sj
            {
                Steps::tick(1u64);
                if cmp_leaf_entry_order(&leaves[sj - 1usize], &leaves[sj]) == Ordering::Greater {
                    leaves.swap(sj - 1usize, sj);
                    sj -= 1usize;
                } else {
                    break;
                }
            }
            si += 1usize;
        }
        let summary = compute_leaves_summary(leaves.as_slice());
        LeafView {
            version: LEAF_VIEW_VERSION,
            leaves,
            summary,
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `LeafView` always advertises the stable, versioned tier.
#[simp]
pub law leaf_view_is_stable(v: &LeafView)
    ensures v.stability_tier().is_stable()
    by crush([LeafView::stability_tier::ensures(v)]);

/// No `LeafEntryView` with `Open`, `Unproved`, `Refuted`, or `Prover` status ever satisfies a gate.
pub law unverified_leaf_never_satisfies_gate(e: &LeafEntryView, gate: GateKind)
    requires e.status == LeafCheckerStatus::Open
        || e.status == LeafCheckerStatus::Unproved
        || e.status == LeafCheckerStatus::Refuted
        || e.status == LeafCheckerStatus::Prover
    ensures !e.satisfies_gate(gate)
    by crush([LeafEntryView::satisfies_gate, LeafCheckerStatus::satisfies_gate]);

/// Non-prelude unproved law count is bounded by total leaf count.
pub law unproved_law_entries_bounded(entries: Seq<LeafEntryView>)
    ensures unproved_law_entries_count_spec(entries) <= entries.len()
    decreases entries.len()
{
    if entries.len() == 0 {
        by crush([unproved_law_entries_count_spec])
    } else {
        let tail = entries.subrange(1, entries.len());
        unproved_law_entries_bounded(tail);
        by crush([unproved_law_entries_count_spec])
    }
}
