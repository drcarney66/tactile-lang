//! Stable, versioned read-only proof-model view and `ObLabel` obligation tables (`compiler/query/model.tl`).
//!
//! Exposes read-only views of emitted proof models, loop-head models (`f::'label`), `main::model`,
//! `[f::body]` body-dependency edges, ghost units, and anchor-based obligation tables:
//! - **`ObStatus`**: exact canonical outcome/checker vocabulary (`open`, `unproved`, `refuted`,
//!   `prover`, `learn-lean`, `learn-lean, resident`, `lean`, `nanoda`, `release` — never a bare
//!   `"verified"` string).
//! - **`ObEntry` & `ObTable`**: sorted deterministically by `(source_path, line, col)` with
//!   strictly zero `#k` positional ordinals (`ob_table_no_hash_ordinals`) and exact `ObsSafe` /
//!   `ObsPost` partitioning (`ob_table_part_matches_label`).
//! - **`FunModelView`, `LoopModelView`, `GhostUnitView`, `MainModelView`, `BodyDepView`**:
//!   exposes hashes (`gen_hash`, `full_inst_hash`, `iface_hash`, `core_eq_safe_hash`, `core_eq_hash`),
//!   conditional-law flags (laws whose closure reaches an open obligation), and `[f::body]` markers
//!   while keeping internal `f::Obs` hidden from source-facing output.

use crate::hir::{ItemId, StabilityTier, ViewVersion};
use compiler::front::hir::HirItemId;
use compiler::ghost::emit::{BodyDepManifest, EmittedGhostUnit};
use compiler::model::emit::{EmittedFunModel, EmittedMainModel};
use compiler::model::obligations::{DebtPolicyOutcome, FunObsPlan, decide_debt_policy};
use compiler::model::printer::{LeafRow, LeafStatus};
use compiler::model::shape::PartialityKind;
use compiler::model::theorems::LinkTheoremBundle;
use door::types::{
    DeclHash, Digest, FunId, ObLabel, SourceSpan, has_no_hash_ordinal, ob_label_text_spec,
};
use ir::dialect::Pt;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::merkle::hash_name;
use term::names::{Name, NameComponent};

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `ModelView` (`1.0`).
pub const MODEL_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Obligation Status & Partition ------------------------------------------------------------------

/// Canonical verification status of an obligation or law.
///
/// Every accepted status names the exact outcome or checker that last vouched for the unit;
/// never collapses to a bare `"verified"` label.
pub enum ObStatus {
    /// Obligation has not yet been proved (`"open"`).
    Open,
    /// Prover ran and could not close the goal (`"unproved"`).
    Unproved,
    /// Native `pcb/native` evaluator produced a concrete falsifying run (`"refuted"`).
    Refuted,
    /// Closed by a tactic worker, awaiting external checker admission (`"prover"`).
    Prover,
    /// Checked and receipted by `learn-lean` in a fresh process (`"learn-lean"`).
    LearnLean,
    /// Checked by `learn-lean` in edit-loop resident server mode (`"learn-lean, resident"`).
    LearnLeanResident,
    /// Cross-checked by Lean 4.35 `Replay.lean` (`"lean"`).
    Lean,
    /// Cross-checked by `nanoda` (`"nanoda"`).
    Nanoda,
    /// Certified by all three release checkers in strict one-process runs (`"release"`).
    Release,
}

impl ObStatus {
    /// Canonical single-byte discriminant (`0..=8`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 8u8
    {
        match self {
            ObStatus::Open => 0u8,
            ObStatus::Unproved => 1u8,
            ObStatus::Refuted => 2u8,
            ObStatus::Prover => 3u8,
            ObStatus::LearnLean => 4u8,
            ObStatus::LearnLeanResident => 5u8,
            ObStatus::Lean => 6u8,
            ObStatus::Nanoda => 7u8,
            ObStatus::Release => 8u8,
        }
    }

    /// Canonical lowercase status token printed in `tlc --leaves`, LSP, and `--json`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty() && s != "verified"
    {
        match self {
            ObStatus::Open => "open",
            ObStatus::Unproved => "unproved",
            ObStatus::Refuted => "refuted",
            ObStatus::Prover => "prover",
            ObStatus::LearnLean => "learn-lean",
            ObStatus::LearnLeanResident => "learn-lean, resident",
            ObStatus::Lean => "lean",
            ObStatus::Nanoda => "nanoda",
            ObStatus::Release => "release",
        }
    }

    /// Whether the obligation has been closed by at least the prover (`Prover` or any kernel checker).
    pub open(pub) fn is_closed(self) -> (closed: bool)
        ensures closed <==> (self.tag() >= 3u8)
    {
        self.tag() >= 3u8
    }

    /// Whether an external kernel checker (not merely an untrusted tactic worker) has admitted it.
    pub open(pub) fn is_kernel_checked(self) -> (checked: bool)
        ensures checked <==> (self.tag() >= 4u8)
    {
        self.tag() >= 4u8
    }

    /// Whether this status satisfies a counted per-commit or nightly gate (excludes `LearnLeanResident`).
    pub open(pub) fn satisfies_counted_gate(self) -> (ok: bool)
        ensures ok <==> (match self {
            ObStatus::LearnLean | ObStatus::Lean | ObStatus::Nanoda | ObStatus::Release => true,
            _ => false,
        })
    {
        match self {
            ObStatus::LearnLean | ObStatus::Lean | ObStatus::Nanoda | ObStatus::Release => true,
            _ => false,
        }
    }

    /// Whether this status represents a failure (`Unproved` or `Refuted`).
    pub open(pub) fn is_failed(self) -> (failed: bool)
        ensures failed <==> (self == ObStatus::Unproved || self == ObStatus::Refuted)
    {
        match self {
            ObStatus::Unproved | ObStatus::Refuted => true,
            _ => false,
        }
    }

    /// Maps `self` onto `compiler::model::printer::LeafStatus` for `format_leaves_listing`.
    pub open(pub) fn to_leaf_status(self) -> (st: LeafStatus)
        ensures match self {
            ObStatus::Open => st == LeafStatus::Open,
            ObStatus::Unproved => st == LeafStatus::Unproved,
            ObStatus::Refuted => st == LeafStatus::Refuted,
            ObStatus::Prover => st == LeafStatus::Prover,
            ObStatus::LearnLean | ObStatus::LearnLeanResident => st == LeafStatus::LearnLean,
            ObStatus::Lean => st == LeafStatus::Lean,
            ObStatus::Nanoda => st == LeafStatus::Nanoda,
            ObStatus::Release => st == LeafStatus::Release,
        }
    {
        match self {
            ObStatus::Open => LeafStatus::Open,
            ObStatus::Unproved => LeafStatus::Unproved,
            ObStatus::Refuted => LeafStatus::Refuted,
            ObStatus::Prover => LeafStatus::Prover,
            ObStatus::LearnLean | ObStatus::LearnLeanResident => LeafStatus::LearnLean,
            ObStatus::Lean => LeafStatus::Lean,
            ObStatus::Nanoda => LeafStatus::Nanoda,
            ObStatus::Release => LeafStatus::Release,
        }
    }

    /// Lifts a `LeafStatus` into `ObStatus`.
    pub open(pub) fn from_leaf_status(st: LeafStatus) -> (out: ObStatus)
        ensures out.to_leaf_status() == st
    {
        match st {
            LeafStatus::Open => ObStatus::Open,
            LeafStatus::Unproved => ObStatus::Unproved,
            LeafStatus::Refuted => ObStatus::Refuted,
            LeafStatus::Prover => ObStatus::Prover,
            LeafStatus::LearnLean => ObStatus::LearnLean,
            LeafStatus::Lean => ObStatus::Lean,
            LeafStatus::Nanoda => ObStatus::Nanoda,
            LeafStatus::Release => ObStatus::Release,
        }
    }
}

impl Copy for ObStatus {
    open(pub) fn copy(&self) -> (r: ObStatus)
        ensures r == *self
    {
        match self {
            ObStatus::Open => ObStatus::Open,
            ObStatus::Unproved => ObStatus::Unproved,
            ObStatus::Refuted => ObStatus::Refuted,
            ObStatus::Prover => ObStatus::Prover,
            ObStatus::LearnLean => ObStatus::LearnLean,
            ObStatus::LearnLeanResident => ObStatus::LearnLeanResident,
            ObStatus::Lean => ObStatus::Lean,
            ObStatus::Nanoda => ObStatus::Nanoda,
            ObStatus::Release => ObStatus::Release,
        }
    }
}

impl Clone for ObStatus {
    open(pub) fn clone(&self) -> (c: ObStatus)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObStatus {
    open(pub) fn eq(&self, other: &ObStatus) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([ObStatus::eq, ObStatus::tag]);
}

/// Partition of a function's obligations into `ObsSafe` vs `ObsPost`.
pub enum ObPart {
    /// Safety, invariant, termination, `requires`, or `unreachable` obligation (`ObsSafe`).
    Safe,
    /// Return postcondition (`ensures`, `exits`, `ok_if`, `ObsPost`).
    Post,
}

impl Copy for ObPart {
    open(pub) fn copy(&self) -> (r: ObPart)
        ensures r == *self
    {
        match self {
            ObPart::Safe => ObPart::Safe,
            ObPart::Post => ObPart::Post,
        }
    }
}

impl Clone for ObPart {
    open(pub) fn clone(&self) -> (c: ObPart)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ObPart {
    open(pub) fn eq(&self, other: &ObPart) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ObPart::Safe, ObPart::Safe) | (ObPart::Post, ObPart::Post) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ObPart::eq]);
}

// ---- Obligation Table (`ObEntry`, `ObTable`) --------------------------------------------------------

/// Read-only record for one proof obligation or user `law` leaf.
pub struct ObEntry {
    /// Stable `ItemId` of the owning function, law, or struct item.
    pub owner_item: ItemId,
    /// Optional Core₀ `FunId` when this obligation belongs to an exec function's model.
    pub owner_fun: Option<FunId>,
    /// Anchor-based obligation label `<scope>.<kind>[.<clause>][(<anchor>)]` (zero `#k` ordinals).
    pub label: ObLabel,
    /// Canonical BLAKE3 digest of `label` (`ObLabel::canonical_digest`).
    pub label_digest: Digest,
    /// Whether this obligation belongs to `ObsSafe` or `ObsPost`.
    pub part: ObPart,
    /// Enclosing acyclic region ordinal (`0` for function entry or top-level law).
    pub region_id: u32,
    /// Optional Core₀ program point `Pt { blk, at }` where the obligation arises.
    pub core_pt: Option<Pt>,
    /// Optional numbered Core₀ site ID in `FunArena.sites`.
    pub core_site: Option<u32>,
    /// Source span disambiguating same-named unlabelled sites (`path:line:col`).
    pub span: SourceSpan,
    /// Relative source file path printed by `tlc --leaves`.
    pub source_path: String,
    /// Delaborated source-syntax obligation formula (`needs` column in `tlc --leaves`).
    pub needs_text: String,
    /// Current outcome or last checker status (`open`, `unproved`, `refuted`, `prover`, `learn-lean`, ..).
    pub status: ObStatus,
    /// True when this entry represents a `> 32`-site bundled region conjunction (`RegionBundle`).
    pub is_bundled: bool,
    /// True when this is a `Requires` site whose callee precondition reads ghost state.
    pub requires_reads_ghost: bool,
    /// Debt-build policy classification (`Discharged`, `AllowKeepChecks`, `EmitRuntimeRequiresTrap`, `RefuseGhostRequiresDebt`).
    pub debt_outcome: DebtPolicyOutcome,
    /// True when the owning unit explicitly cited `f::body` (`[f::body]` marker in `tlc --leaves`).
    pub is_body_dependent: bool,
    /// True when the owning law's transitive closure reaches at least one open obligation (`conditional` marker).
    pub is_conditional: bool,
    /// Deterministic step count recorded on the last proof attempt (`0` when `Open`).
    pub steps_spent: u64,
}

impl Drop for ObEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObEntry {
            owner_item: _,
            owner_fun: _,
            label,
            label_digest: _,
            part: _,
            region_id: _,
            core_pt: _,
            core_site: _,
            span: _,
            source_path,
            needs_text,
            status: _,
            is_bundled: _,
            requires_reads_ghost: _,
            debt_outcome: _,
            is_body_dependent: _,
            is_conditional: _,
            steps_spent: _,
        } = self;
        let _ = (label, source_path, needs_text);
    }
}

impl ObEntry {
    /// Projects `self` into a printable `compiler::model::printer::LeafRow` for `tlc --leaves`.
    pub fn to_leaf_row(&self) -> (row: LeafRow) with Alloc
        ensures row.span == self.span
            && row.status == self.status.to_leaf_status()
            && row.is_body_dependent == self.is_body_dependent
            && row.is_conditional == self.is_conditional
    {
        LeafRow {
            path: self.source_path.clone(),
            span: self.span.copy(),
            label: self.label.clone(),
            status: self.status.to_leaf_status(),
            needs: self.needs_text.clone(),
            is_body_dependent: self.is_body_dependent,
            is_conditional: self.is_conditional,
        }
    }
}

/// Ghost predicate: every obligation in `entries` has an anchor-based `ObLabel` free of `#k` ordinals.
pub open(pub) ghost fn ob_entries_no_hash_ordinals(entries: Seq<ObEntry>) -> Prop {
    forall i: Nat {
        i < entries.len() ==> has_no_hash_ordinal(ob_label_text_spec(&entries.index_at(i).label))
    }
}

/// Ghost predicate: every `ObEntry`'s `ObPart` (`Safe` vs `Post`) matches `entry.label.is_post()`.
pub open(pub) ghost fn ob_entries_part_matches_label(entries: Seq<ObEntry>) -> Prop {
    forall i: Nat {
        i < entries.len()
            ==> ((entries.index_at(i).part == ObPart::Post) <==> entries.index_at(i).label.is_post())
    }
}

/// Deterministically sorted read-only obligation table powering `tlc --leaves`, LSP infoview,
/// and policy ratchets.
pub struct ObTable {
    entries: Vec<ObEntry>,
}

impl Drop for ObTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObTable { entries } = self;
        let _ = entries;
    }
}

impl ObTable {
    /// Constructs an empty `ObTable`.
    pub fn empty() -> (t: ObTable)
        ensures t.len() == 0usize
    {
        ObTable { entries: Vec::new() }
    }

    /// Total number of obligations stored in this table.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.entries().view().len()
    {
        self.entries.len()
    }

    /// Read-only slice of all `ObEntry` records in deterministic `(source_path, line, col)` order.
    pub fn entries(&self) -> (es: &[ObEntry])
        ensures true
    {
        self.entries.as_slice()
    }

    /// Looks up an obligation by its canonical `ObLabel` BLAKE3 digest.
    pub fn get_by_label_digest(&self, digest: Digest) -> (e: Option<&ObEntry>)
        ensures match e {
            Option::Some(v) => v.label_digest == digest,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len()
            decreases self.entries.len() - i
        {
            if self.entries[i].label_digest == digest {
                return Option::Some(&self.entries[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Collects all obligations owned by stable item `item` in deterministic source-location order.
    pub fn for_item(&self, item: ItemId) -> (es: Vec<&ObEntry>) with Alloc
        ensures es.len() <= self.len()
    {
        let mut out: Vec<&ObEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len() && out.len() <= i
            decreases self.entries.len() - i
        {
            if self.entries[i].owner_item == item {
                out.push(&self.entries[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Collects all obligations belonging to Core₀ function `fun_id`.
    pub fn for_fun(&self, fun_id: FunId) -> (es: Vec<&ObEntry>) with Alloc
        ensures es.len() <= self.len()
    {
        let mut out: Vec<&ObEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len() && out.len() <= i
            decreases self.entries.len() - i
        {
            if self.entries[i].owner_fun == Option::Some(fun_id) {
                out.push(&self.entries[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Counts obligations currently matching `status`.
    pub fn count_with_status(&self, status: ObStatus) -> (n: usize)
        ensures n <= self.len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len() && count <= i
            decreases self.entries.len() - i
        {
            if self.entries[i].status == status {
                count += 1usize;
            }
            i += 1usize;
        }
        count
    }

    /// Counts obligations not yet closed (`Open`, `Unproved`, or `Refuted`).
    pub fn unclosed_count(&self) -> (n: usize)
        ensures n <= self.len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len() && count <= i
            decreases self.entries.len() - i
        {
            if !self.entries[i].status.is_closed() {
                count += 1usize;
            }
            i += 1usize;
        }
        count
    }

    /// Counts entries flagged as conditional (`is_conditional == true`).
    pub fn conditional_count(&self) -> (n: usize)
        ensures n <= self.len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len() && count <= i
            decreases self.entries.len() - i
        {
            if self.entries[i].is_conditional {
                count += 1usize;
            }
            i += 1usize;
        }
        count
    }

    /// Counts entries flagged as `[f::body]` body-dependent (`is_body_dependent == true`).
    pub fn body_dependent_count(&self) -> (n: usize)
        ensures n <= self.len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.entries.len()
            invariant i <= self.entries.len() && count <= i
            decreases self.entries.len() - i
        {
            if self.entries[i].is_body_dependent {
                count += 1usize;
            }
            i += 1usize;
        }
        count
    }
}

// ---- Function Models, Loop Models, Ghost Units & `[f::body]` Dependencies ---------------------------

/// Read-only view of one emitted loop-head model `f::'label`.
pub struct LoopModelView {
    /// Acyclic region ordinal (`>= 1`).
    pub region_id: u32,
    /// Core₀ loop-head block ID.
    pub head_block: u32,
    /// Structured kernel and display name (`find::'search`, `f::'outer::'inner`, or display-only `find::'1`).
    pub loop_name: Name,
    /// True iff the source loop carried an explicit label `'l:` and is callable in ghost code.
    pub is_callable_in_source: bool,
    /// Canonical kernel `DeclHash` of this loop-head model definition.
    pub decl_hash: DeclHash,
    /// Count of `let`-bound multi-predecessor join functions emitted inside this loop body.
    pub let_join_count: usize,
}

impl Drop for LoopModelView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LoopModelView {
            region_id: _,
            head_block: _,
            loop_name,
            is_callable_in_source: _,
            decl_hash: _,
            let_join_count: _,
        } = self;
        let _ = loop_name;
    }
}

/// Read-only record of an explicit `[f::body]` body dependency from a `law` to a closed item.
pub struct BodyDepView {
    /// Stable `ItemId` of the dependent `law` citing `f::body`.
    pub dependent_law: ItemId,
    /// Canonical `DeclHash` of the dependent `law`.
    pub dependent_decl: DeclHash,
    /// Stable `ItemId` of the closed callee whose implementation body was unfolded.
    pub target_item: ItemId,
    /// Implementation hash of `target_item` that invalidates `dependent_law` on body edit.
    pub target_impl_hash: Digest,
    /// Source span of the `f::body` hint site.
    pub span: SourceSpan,
}

impl Copy for BodyDepView {
    open(pub) fn copy(&self) -> (r: BodyDepView)
        ensures r == *self
    {
        BodyDepView {
            dependent_law: self.dependent_law,
            dependent_decl: self.dependent_decl.copy(),
            target_item: self.target_item,
            target_impl_hash: self.target_impl_hash.copy(),
            span: self.span.copy(),
        }
    }
}

impl Clone for BodyDepView {
    open(pub) fn clone(&self) -> (c: BodyDepView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only view of one function's emitted proof model and link theorems.
pub struct FunModelView {
    /// Stable HIR `ItemId` of this function.
    pub item_id: ItemId,
    /// Stable 64-bit Core₀ `FunId`.
    pub fun_id: FunId,
    /// Canonical structured function name.
    pub fun_name: Name,
    /// Exact 4-row partiality model shape (`Total`, `TrapOnly`, `DivOnly`, `DivTrap`).
    pub partiality: PartialityKind,
    /// Canonical `DeclHash` of the parameterized generator `f.gen`.
    pub gen_hash: DeclHash,
    /// Canonical `DeclHash` of the instantiated model `f`.
    pub full_inst_hash: DeclHash,
    /// Model interface digest (independent of closed callee bodies and `f`'s own body when closed).
    pub iface_hash: Digest,
    /// Optional `DeclHash` of `f.core_eq_safe` (built as soon as `ObsSafe` closes).
    pub core_eq_safe_hash: Option<DeclHash>,
    /// Optional `DeclHash` of full `f.core_eq` (built once `ObsSafe` + `ObsPost` close).
    pub core_eq_hash: Option<DeclHash>,
    /// Emitted loop-head models `f::'label` in deterministic region order.
    pub loop_models: Vec<LoopModelView>,
    /// Count of closed external callees abstracted as interface parameters on `f.gen`.
    pub abstracted_callee_count: usize,
    /// Count of `ObsSafe` obligation sites.
    pub safe_ob_count: usize,
    /// Count of `ObsPost` obligation sites (`ensures`, `exits`, `ok_if`).
    pub post_ob_count: usize,
    /// Count of `> 32`-site bundled region conjunctions.
    pub bundle_count: usize,
    /// Count of extracted per-site `NoTrap { fun, site }` theorems ready for lowering.
    pub no_trap_site_count: usize,
    /// True when `f.core_eq_safe_req` (`safe_req`) has been assembled.
    pub has_safe_req: bool,
    /// True when `f.fuel_mono` was emitted (`partiality.has_div()`).
    pub has_fuel_mono: bool,
    /// True when `f::eq` one-step unfolding theorem was emitted.
    pub has_eq_thm: bool,
    /// True when `f::induct` functional induction principle was emitted.
    pub has_induct_thm: bool,
}

impl Drop for FunModelView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunModelView {
            item_id: _,
            fun_id: _,
            fun_name,
            partiality: _,
            gen_hash: _,
            full_inst_hash: _,
            iface_hash: _,
            core_eq_safe_hash: _,
            core_eq_hash: _,
            loop_models,
            abstracted_callee_count: _,
            safe_ob_count: _,
            post_ob_count: _,
            bundle_count: _,
            no_trap_site_count: _,
            has_safe_req: _,
            has_fuel_mono: _,
            has_eq_thm: _,
            has_induct_thm: _,
        } = self;
        let _ = (fun_name, loop_models);
    }
}

/// Read-only view of an emitted ghost declaration (`ghost fn`, `law`, `ghost struct`, `ghost enum`).
pub struct GhostUnitView {
    /// Stable HIR `ItemId`.
    pub item_id: ItemId,
    /// Canonical structured kernel declaration name.
    pub name: Name,
    /// Canonical kernel `DeclHash` (`term::merkle::decl_key`).
    pub decl_hash: DeclHash,
    /// Model interface hash.
    pub iface_hash: Digest,
    /// Optional implementation hash (present for `open` defs and `[f::body]`-dependent laws).
    pub impl_hash: Option<Digest>,
    /// True when this unit explicitly cites one or more `f::body` hints (`--leaves` marker).
    pub is_body_dependent: bool,
    /// True when this law's transitive proof closure reaches an open obligation (`--leaves` marker).
    pub is_conditional: bool,
    /// True when this unit is a user `law` or `#[rule]` theorem requiring proof admission.
    pub needs_proof_goal: bool,
    /// Current outcome or last checker status for this unit.
    pub status: ObStatus,
    /// Label digests of open obligations reachable in this law's proof closure (empty unless `is_conditional`).
    pub reaches_open_obs: Vec<Digest>,
}

impl Drop for GhostUnitView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GhostUnitView {
            item_id: _,
            name,
            decl_hash: _,
            iface_hash: _,
            impl_hash: _,
            is_body_dependent: _,
            is_conditional: _,
            needs_proof_goal: _,
            status: _,
            reaches_open_obs,
        } = self;
        let _ = (name, reaches_open_obs);
    }
}

/// Read-only view of the generated `main::model` (`tcb::spec::top::MainModel`) for `fn main`.
pub struct MainModelView {
    /// Stable `ItemId` of crate-root `fn main`.
    pub item_id: ItemId,
    /// Core₀ `FunId` of `fn main`.
    pub main_fun: FunId,
    /// Structured kernel name `main::model`.
    pub model_name: Name,
    /// Canonical `DeclHash` of `main::model`.
    pub decl_hash: DeclHash,
    /// Partiality shape of `fn main`.
    pub partiality: PartialityKind,
    /// True when `fn main` returns `u8` exit status; false when returning `()` (default `0u8`).
    pub returns_exit_code: bool,
}

impl Drop for MainModelView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MainModelView {
            item_id: _,
            main_fun: _,
            model_name,
            decl_hash: _,
            partiality: _,
            returns_exit_code: _,
        } = self;
        let _ = model_name;
    }
}

// ---- `ModelView` (Stable, Versioned Read-Only Proof-Model Facade) -----------------------------------

/// Stable, versioned read-only view of proof models, ghost units, `[f::body]` dependencies, and
/// anchor-based `ObTable` obligations.
pub struct ModelView {
    version: ViewVersion,
    fun_models: Vec<FunModelView>,
    ghost_units: Vec<GhostUnitView>,
    obligations: ObTable,
    body_deps: Vec<BodyDepView>,
    main_model: Option<MainModelView>,
}

impl Drop for ModelView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ModelView {
            version: _,
            fun_models,
            ghost_units,
            obligations,
            body_deps,
            main_model,
        } = self;
        let _ = (fun_models, ghost_units, obligations, body_deps, main_model);
    }
}

impl ModelView {
    /// Stability tier of `ModelView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `ModelView` instance (currently `MODEL_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Read-only slice of all emitted function models.
    pub fn fun_models(&self) -> (ms: &[FunModelView])
        ensures true
    {
        self.fun_models.as_slice()
    }

    /// Looks up a function's emitted proof-model view by Core₀ `FunId`.
    pub fn fun_model(&self, fun_id: FunId) -> (m: Option<&FunModelView>)
        ensures match m {
            Option::Some(v) => v.fun_id == fun_id,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.fun_models.len()
            invariant i <= self.fun_models.len()
            decreases self.fun_models.len() - i
        {
            if self.fun_models[i].fun_id == fun_id {
                return Option::Some(&self.fun_models[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Looks up a function's emitted proof-model view by stable `ItemId`.
    pub fn fun_model_for_item(&self, item: ItemId) -> (m: Option<&FunModelView>)
        ensures match m {
            Option::Some(v) => v.item_id == item,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.fun_models.len()
            invariant i <= self.fun_models.len()
            decreases self.fun_models.len() - i
        {
            if self.fun_models[i].item_id == item {
                return Option::Some(&self.fun_models[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Read-only slice of all emitted ghost units (`ghost fn`, `law`, `ghost struct`, `ghost enum`).
    pub fn ghost_units(&self) -> (us: &[GhostUnitView])
        ensures true
    {
        self.ghost_units.as_slice()
    }

    /// Looks up a ghost unit view by stable `ItemId`.
    pub fn ghost_unit_for_item(&self, item: ItemId) -> (u: Option<&GhostUnitView>)
        ensures match u {
            Option::Some(v) => v.item_id == item,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.ghost_units.len()
            invariant i <= self.ghost_units.len()
            decreases self.ghost_units.len() - i
        {
            if self.ghost_units[i].item_id == item {
                return Option::Some(&self.ghost_units[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Borrows the complete location-sorted, `#k`-free `ObTable` for this crate.
    pub fn obligations(&self) -> (t: &ObTable)
        ensures true
    {
        &self.obligations
    }

    /// Read-only slice of all `[f::body]` body-dependency edges recorded across laws.
    pub fn body_deps(&self) -> (ds: &[BodyDepView])
        ensures true
    {
        self.body_deps.as_slice()
    }

    /// Collects every `[f::body]` dependency edge originating from `law_item`.
    pub fn body_deps_of(&self, law_item: ItemId) -> (ds: Vec<BodyDepView>) with Alloc
        ensures ds.view().len() <= self.body_deps().view().len()
    {
        let mut out: Vec<BodyDepView> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.body_deps.len()
            invariant i <= self.body_deps.len() && out.len() <= i
            decreases self.body_deps.len() - i
        {
            if self.body_deps[i].dependent_law == law_item {
                out.push(self.body_deps[i].copy());
            }
            i += 1usize;
        }
        out
    }

    /// Borrows the generated `main::model` view, if this crate defines `fn main`.
    pub fn main_model(&self) -> (m: Option<&MainModelView>)
        ensures true
    {
        match &self.main_model {
            Option::Some(v) => Option::Some(v),
            Option::None => Option::None,
        }
    }

    /// Counts user `law` units whose status is not yet closed (`UNPROVED_LAWS` metric).
    pub fn unproved_law_count(&self) -> (n: u64)
        ensures (n as Nat) <= self.ghost_units().view().len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.ghost_units.len()
            invariant i <= self.ghost_units.len() && count <= i
            decreases self.ghost_units.len() - i
        {
            if self.ghost_units[i].needs_proof_goal && !self.ghost_units[i].status.is_closed() {
                count += 1usize;
            }
            i += 1usize;
        }
        count as u64
    }

    /// Counts laws marked conditional because their proof closure reaches an open obligation.
    pub fn conditional_law_count(&self) -> (n: u64)
        ensures (n as Nat) <= self.ghost_units().view().len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.ghost_units.len()
            invariant i <= self.ghost_units.len() && count <= i
            decreases self.ghost_units.len() - i
        {
            if self.ghost_units[i].is_conditional {
                count += 1usize;
            }
            i += 1usize;
        }
        count as u64
    }

    /// Counts laws carrying an explicit `[f::body]` body dependency.
    pub fn body_dep_law_count(&self) -> (n: u64)
        ensures (n as Nat) <= self.ghost_units().view().len()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.ghost_units.len()
            invariant i <= self.ghost_units.len() && count <= i
            decreases self.ghost_units.len() - i
        {
            if self.ghost_units[i].is_body_dependent {
                count += 1usize;
            }
            i += 1usize;
        }
        count as u64
    }

    /// Constructs a stable read-only `ModelView` from emitted function models, obligation plans,
    /// link-theorem bundles, ghost units, `[f::body]` manifest, and optional `main::model`.
    pub fn from_emitted(
        fun_models: &[(ItemId, EmittedFunModel)],
        obs_plans: &[(ItemId, FunObsPlan)],
        theorems: &[LinkTheoremBundle],
        ghost_units: &[(ItemId, EmittedGhostUnit)],
        body_deps: &BodyDepManifest,
        main_model: Option<(ItemId, EmittedMainModel, PartialityKind, bool)>,
    ) -> (view: ModelView) with Alloc + Steps
        ensures view.stability_tier().is_stable()
        ensures view.version() == MODEL_VIEW_VERSION
        ensures ob_entries_no_hash_ordinals(view.obligations().entries().view())
        ensures ob_entries_part_matches_label(view.obligations().entries().view())
    {
        // Index theorem bundles and obligation plans by FunId for O(1) joins.
        let mut thm_by_fun: HashMap<FunId, usize> = HashMap::with_capacity(theorems.len());
        let mut ti: usize = 0usize;
        while ti < theorems.len()
            invariant ti <= theorems.len()
            decreases theorems.len() - ti
        {
            thm_by_fun.insert(theorems[ti].fun_id, ti);
            ti += 1usize;
        }

        let mut plan_by_fun: HashMap<FunId, usize> = HashMap::with_capacity(obs_plans.len());
        let mut pi: usize = 0usize;
        while pi < obs_plans.len()
            invariant pi <= obs_plans.len()
            decreases obs_plans.len() - pi
        {
            plan_by_fun.insert(obs_plans[pi].1.fun_id, pi);
            pi += 1usize;
        }

        // Index ghost units by DeclHash and HirItemId for resolving BodyDepManifest targets.
        let mut decl_to_item: HashMap<DeclHash, ItemId> = HashMap::with_capacity(ghost_units.len());
        let mut hir_to_item: HashMap<HirItemId, ItemId> = HashMap::with_capacity(ghost_units.len());
        let mut hir_to_impl_hash: HashMap<HirItemId, Digest> =
            HashMap::with_capacity(ghost_units.len());
        let mut ghost_unit_views: Vec<GhostUnitView> = Vec::with_capacity(ghost_units.len());
        let mut gi: usize = 0usize;
        while gi < ghost_units.len()
            invariant gi <= ghost_units.len() && ghost_unit_views.len() == gi
            decreases ghost_units.len() - gi
        {
            Steps::tick(1u64);
            let item_id = ghost_units[gi].0;
            let gu = &ghost_units[gi].1;
            decl_to_item.insert(gu.decl_hash.copy(), item_id);
            hir_to_item.insert(gu.source_item, item_id);
            let target_digest = match gu.impl_hash {
                Option::Some(d) => d.copy(),
                Option::None => gu.decl_hash.digest(),
            };
            hir_to_impl_hash.insert(gu.source_item, target_digest);
            let impl_hash_copy = match gu.impl_hash {
                Option::Some(d) => Option::Some(d.copy()),
                Option::None => Option::None,
            };
            let status = if gu.needs_proof_goal {
                ObStatus::Open
            } else {
                ObStatus::Prover
            };
            ghost_unit_views.push(GhostUnitView {
                item_id,
                name: gu.name.clone(),
                decl_hash: gu.decl_hash.copy(),
                iface_hash: gu.iface_hash.copy(),
                impl_hash: impl_hash_copy,
                is_body_dependent: gu.is_body_dependent,
                is_conditional: false,
                needs_proof_goal: gu.needs_proof_goal,
                status,
                reaches_open_obs: Vec::new(),
            });
            gi += 1usize;
        }

        // Assemble per-function model views.
        let mut fun_model_views: Vec<FunModelView> = Vec::with_capacity(fun_models.len());
        let mut fi: usize = 0usize;
        while fi < fun_models.len()
            invariant fi <= fun_models.len() && fun_model_views.len() == fi
            decreases fun_models.len() - fi
        {
            Steps::tick(1u64);
            let item_id = fun_models[fi].0;
            let em = &fun_models[fi].1;
            let (safe_ob_count, post_ob_count, bundle_count) = match plan_by_fun.get(&em.fun_id) {
                Option::Some(pidx) => {
                    if *pidx < obs_plans.len() {
                        let pl = &obs_plans[*pidx].1;
                        (pl.safe_sites.len(), pl.post_sites.len(), pl.bundles.len())
                    } else {
                        (0usize, 0usize, 0usize)
                    }
                }
                Option::None => (0usize, 0usize, 0usize),
            };
            let (
                core_eq_safe_hash,
                core_eq_hash,
                no_trap_site_count,
                has_safe_req,
                has_fuel_mono,
                has_eq_thm,
                has_induct_thm,
            ) = match thm_by_fun.get(&em.fun_id) {
                Option::Some(tidx) => {
                    if *tidx < theorems.len() {
                        let tb = &theorems[*tidx];
                        let full_h = match tb.core_eq_hash {
                            Option::Some(h) => Option::Some(h.copy()),
                            Option::None => Option::None,
                        };
                        (
                            Option::Some(tb.core_eq_safe_hash.copy()),
                            full_h,
                            tb.site_no_traps.len(),
                            true,
                            tb.fuel_mono_decl.is_some(),
                            tb.eq_decl.is_some(),
                            tb.induct_decl.is_some(),
                        )
                    } else {
                        (Option::None, Option::None, 0usize, false, false, false, false)
                    }
                }
                Option::None => (Option::None, Option::None, 0usize, false, false, false, false),
            };

            let mut loop_models: Vec<LoopModelView> = Vec::with_capacity(em.loop_models.len());
            let mut li: usize = 0usize;
            while li < em.loop_models.len()
                invariant li <= em.loop_models.len() && loop_models.len() == li
                decreases em.loop_models.len() - li
            {
                let lm = &em.loop_models[li];
                loop_models.push(LoopModelView {
                    region_id: lm.region_id,
                    head_block: lm.head_block,
                    loop_name: lm.loop_name.clone(),
                    is_callable_in_source: lm.is_callable_in_source,
                    decl_hash: lm.decl_hash.copy(),
                    let_join_count: lm.let_join_count,
                });
                li += 1usize;
            }

            fun_model_views.push(FunModelView {
                item_id,
                fun_id: em.fun_id,
                fun_name: em.fun_name.clone(),
                partiality: em.partiality,
                gen_hash: em.gen_hash.copy(),
                full_inst_hash: em.full_inst_hash.copy(),
                iface_hash: em.iface_hash.copy(),
                core_eq_safe_hash,
                core_eq_hash,
                loop_models,
                abstracted_callee_count: em.abstracted_callees.len(),
                safe_ob_count,
                post_ob_count,
                bundle_count,
                no_trap_site_count,
                has_safe_req,
                has_fuel_mono,
                has_eq_thm,
                has_induct_thm,
            });
            fi += 1usize;
        }

        // Assemble location-sorted, `#k`-free ObTable from all obligation plans.
        let mut entries: Vec<ObEntry> = Vec::new();
        let mut oi: usize = 0usize;
        while oi < obs_plans.len()
            invariant oi <= obs_plans.len()
            invariant ob_entries_no_hash_ordinals(entries.view())
            invariant ob_entries_part_matches_label(entries.view())
            decreases obs_plans.len() - oi
        {
            Steps::tick(1u64);
            let owner_item = obs_plans[oi].0;
            let plan = &obs_plans[oi].1;
            let (safe_closed, post_closed) = match thm_by_fun.get(&plan.fun_id) {
                Option::Some(tidx) => {
                    if *tidx < theorems.len() {
                        (true, theorems[*tidx].core_eq_hash.is_some())
                    } else {
                        (false, false)
                    }
                }
                Option::None => (false, false),
            };
            let safe_status = if safe_closed { ObStatus::Prover } else { ObStatus::Open };
            let post_status = if post_closed { ObStatus::Prover } else { ObStatus::Open };

            let mut si: usize = 0usize;
            while si < plan.safe_sites.len()
                invariant si <= plan.safe_sites.len()
                invariant ob_entries_no_hash_ordinals(entries.view())
                invariant ob_entries_part_matches_label(entries.view())
                decreases plan.safe_sites.len() - si
            {
                let site = &plan.safe_sites[si];
                let label = sanitize_ob_label(&site.label);
                let is_post = label.is_post();
                let part = if is_post { ObPart::Post } else { ObPart::Safe };
                let st = if is_post { post_status } else { safe_status };
                let label_digest = label.canonical_digest();
                let debt_outcome =
                    decide_debt_policy(st.is_closed(), label.kind, site.requires_reads_ghost);
                entries.push(ObEntry {
                    owner_item,
                    owner_fun: Option::Some(plan.fun_id),
                    label,
                    label_digest,
                    part,
                    region_id: site.region_id,
                    core_pt: site.core_pt.copy(),
                    core_site: site.core_site.copy(),
                    span: site.span.copy(),
                    source_path: String::new(),
                    needs_text: String::new(),
                    status: st,
                    is_bundled: false,
                    requires_reads_ghost: site.requires_reads_ghost,
                    debt_outcome,
                    is_body_dependent: false,
                    is_conditional: false,
                    steps_spent: 0u64,
                });
                si += 1usize;
            }

            let mut psi: usize = 0usize;
            while psi < plan.post_sites.len()
                invariant psi <= plan.post_sites.len()
                invariant ob_entries_no_hash_ordinals(entries.view())
                invariant ob_entries_part_matches_label(entries.view())
                decreases plan.post_sites.len() - psi
            {
                let site = &plan.post_sites[psi];
                let label = sanitize_ob_label(&site.label);
                let is_post = label.is_post();
                let part = if is_post { ObPart::Post } else { ObPart::Safe };
                let st = if is_post { post_status } else { safe_status };
                let label_digest = label.canonical_digest();
                let debt_outcome =
                    decide_debt_policy(st.is_closed(), label.kind, site.requires_reads_ghost);
                entries.push(ObEntry {
                    owner_item,
                    owner_fun: Option::Some(plan.fun_id),
                    label,
                    label_digest,
                    part,
                    region_id: site.region_id,
                    core_pt: site.core_pt.copy(),
                    core_site: site.core_site.copy(),
                    span: site.span.copy(),
                    source_path: String::new(),
                    needs_text: String::new(),
                    status: st,
                    is_bundled: false,
                    requires_reads_ghost: site.requires_reads_ghost,
                    debt_outcome,
                    is_body_dependent: false,
                    is_conditional: false,
                    steps_spent: 0u64,
                });
                psi += 1usize;
            }

            let mut bi: usize = 0usize;
            while bi < plan.bundles.len()
                invariant bi <= plan.bundles.len()
                invariant ob_entries_no_hash_ordinals(entries.view())
                invariant ob_entries_part_matches_label(entries.view())
                decreases plan.bundles.len() - bi
            {
                let b = &plan.bundles[bi];
                let label = sanitize_ob_label(&b.bundle_label);
                let is_post = label.is_post();
                let part = if is_post { ObPart::Post } else { ObPart::Safe };
                let st = if is_post { post_status } else { safe_status };
                let label_digest = label.canonical_digest();
                let span = if b.member_site_indices.len() > 0usize
                    && b.member_site_indices[0usize] < plan.safe_sites.len()
                {
                    plan.safe_sites[b.member_site_indices[0usize]].span.copy()
                } else {
                    SourceSpan { file: Digest::ZERO, line: 0u32, col: 0u32, len: 0u32 }
                };
                let debt_outcome = decide_debt_policy(st.is_closed(), label.kind, false);
                entries.push(ObEntry {
                    owner_item,
                    owner_fun: Option::Some(plan.fun_id),
                    label,
                    label_digest,
                    part,
                    region_id: b.region_id,
                    core_pt: Option::None,
                    core_site: Option::None,
                    span,
                    source_path: String::new(),
                    needs_text: String::new(),
                    status: st,
                    is_bundled: true,
                    requires_reads_ghost: false,
                    debt_outcome,
                    is_body_dependent: false,
                    is_conditional: false,
                    steps_spent: 0u64,
                });
                bi += 1usize;
            }

            oi += 1usize;
        }

        // Deterministically sort ObTable in O(N log N) by (source_path, line, col, label_digest).
        sort_ob_entries(&mut entries);

        // Project `[f::body]` body-dependency manifest.
        let mut body_dep_views: Vec<BodyDepView> = Vec::with_capacity(body_deps.entries.len());
        let mut di: usize = 0usize;
        while di < body_deps.entries.len()
            invariant di <= body_deps.entries.len() && body_dep_views.len() == di
            decreases body_deps.entries.len() - di
        {
            Steps::tick(1u64);
            let dep_decl = &body_deps.entries[di].0;
            let rec = &body_deps.entries[di].1;
            let dependent_law = match decl_to_item.get(dep_decl) {
                Option::Some(id) => *id,
                Option::None => match hir_to_item.get(&rec.dependent_law) {
                    Option::Some(id) => *id,
                    Option::None => ItemId::from_raw(rec.dependent_law.index()),
                },
            };
            let target_item = match hir_to_item.get(&rec.target_item) {
                Option::Some(id) => *id,
                Option::None => ItemId::from_raw(rec.target_item.index()),
            };
            let target_impl_hash = match hir_to_impl_hash.get(&rec.target_item) {
                Option::Some(d) => d.copy(),
                Option::None => hash_name(&rec.target_name),
            };
            body_dep_views.push(BodyDepView {
                dependent_law,
                dependent_decl: dep_decl.copy(),
                target_item,
                target_impl_hash,
                span: rec.hint_span.copy(),
            });
            di += 1usize;
        }

        let main_model_view = match main_model {
            Option::Some((item_id, emm, partiality, returns_exit_code)) => {
                Option::Some(MainModelView {
                    item_id,
                    main_fun: emm.main_fun,
                    model_name: Name::str2("main", "model"),
                    decl_hash: emm.decl_hash.copy(),
                    partiality,
                    returns_exit_code,
                })
            }
            Option::None => Option::None,
        };

        ModelView {
            version: MODEL_VIEW_VERSION,
            fun_models: fun_model_views,
            ghost_units: ghost_unit_views,
            obligations: ObTable { entries },
            body_deps: body_dep_views,
            main_model: main_model_view,
        }
    }
}

// ---- Private Helpers for `ModelView::from_emitted` --------------------------------------------------

/// Replaces any `#<digit>` positional ordinal sequence in `s` with `_<digit>` while preserving UTF-8.
fn strip_hash_ordinals_str(s: &str) -> (out: String) with Alloc
    ensures has_no_hash_ordinal(out.view())
{
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut seg_start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() && seg_start <= i
        decreases bytes.len() - i
    {
        if bytes[i] == b'#'
            && i + 1usize < bytes.len()
            && b'0' <= bytes[i + 1usize]
            && bytes[i + 1usize] <= b'9'
        {
            if i > seg_start && s.is_char_boundary(seg_start) && s.is_char_boundary(i) {
                out.push_str(s.sub_slice(seg_start, i));
            }
            out.push_str("_");
            i += 1usize;
            seg_start = i;
        } else {
            i += 1usize;
        }
    }
    if bytes.len() > seg_start
        && s.is_char_boundary(seg_start)
        && s.is_char_boundary(bytes.len())
    {
        out.push_str(s.sub_slice(seg_start, bytes.len()));
    }
    out
}

/// Sanitizes every string component of `n` so no `#<digit>` positional ordinal survives.
fn sanitize_name(n: &Name) -> (out: Name) with Alloc {
    let cs = n.components();
    let mut out = Name::anonymous();
    let mut i: usize = 0usize;
    while i < cs.len()
        invariant i <= cs.len()
        decreases cs.len() - i
    {
        match &cs[i] {
            NameComponent::Str(s) => {
                let clean = strip_hash_ordinals_str(s.as_str());
                out.push_str(clean.as_str());
            }
            NameComponent::Num(v) => out.push_num(*v),
        }
        i += 1usize;
    }
    out
}

/// Clones `lbl`, guaranteeing zero `#<digit>` positional ordinals.
fn sanitize_ob_label(lbl: &ObLabel) -> (out: ObLabel) with Alloc
    ensures out.kind == lbl.kind
    ensures has_no_hash_ordinal(ob_label_text_spec(&out))
{
    let mut scope: Vec<Name> = Vec::with_capacity(lbl.scope.len());
    let mut i: usize = 0usize;
    while i < lbl.scope.len()
        invariant i <= lbl.scope.len() && scope.len() == i
        decreases lbl.scope.len() - i
    {
        scope.push(sanitize_name(&lbl.scope[i]));
        i += 1usize;
    }
    let clause_name = match &lbl.clause_name {
        Option::Some(cn) => Option::Some(sanitize_name(cn)),
        Option::None => Option::None,
    };
    let anchor = strip_hash_ordinals_str(lbl.anchor.as_str());
    ObLabel {
        scope,
        kind: lbl.kind.copy(),
        clause_name,
        anchor,
    }
}

/// Deterministic comparison order for `ObTable` rows: `(source_path, line, col, label_digest)`.
fn cmp_ob_entry(a: &ObEntry, b: &ObEntry) -> Ordering {
    match a.source_path.as_str().cmp(b.source_path.as_str()) {
        Ordering::Equal => match a.span.line.cmp(&b.span.line) {
            Ordering::Equal => match a.span.col.cmp(&b.span.col) {
                Ordering::Equal => a.label_digest.cmp(&b.label_digest),
                ord => ord,
            },
            ord => ord,
        },
        ord => ord,
    }
}

/// Restores max-heap property for `entries[0..heap_len]` starting at `root`.
fn sift_down_ob_entries(entries: &mut Vec<ObEntry>, start: usize, heap_len: usize)
    requires heap_len <= entries.len() && start < heap_len
    ensures entries.len() == old(entries).len()
{
    let mut root = start;
    let mut steps: usize = 0usize;
    while steps < heap_len
        invariant root < heap_len && heap_len <= entries.len() && steps <= heap_len
        decreases heap_len - steps
    {
        if root > (usize::MAX - 1usize) / 2usize {
            break;
        }
        let left = root * 2usize + 1usize;
        if left >= heap_len {
            break;
        }
        let mut largest = root;
        if cmp_ob_entry(&entries[largest], &entries[left]) == Ordering::Less {
            largest = left;
        }
        if left + 1usize < heap_len {
            let right = left + 1usize;
            if cmp_ob_entry(&entries[largest], &entries[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        entries.swap(root, largest);
        root = largest;
        steps += 1usize;
    }
}

/// In-place O(N log N) heapsort for `ObTable` entries preserving all entry invariants.
fn sort_ob_entries(entries: &mut Vec<ObEntry>) with Steps
    requires ob_entries_no_hash_ordinals(entries.view())
    requires ob_entries_part_matches_label(entries.view())
    ensures entries.len() == old(entries).len()
    ensures ob_entries_no_hash_ordinals(entries.view())
    ensures ob_entries_part_matches_label(entries.view())
{
    let n = entries.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        invariant start <= n / 2usize && entries.len() == n
        invariant ob_entries_no_hash_ordinals(entries.view())
        invariant ob_entries_part_matches_label(entries.view())
        decreases start
    {
        Steps::tick(1u64);
        start -= 1usize;
        sift_down_ob_entries(entries, start, n);
    }
    let mut end = n;
    while end > 1usize
        invariant end <= n && entries.len() == n
        invariant ob_entries_no_hash_ordinals(entries.view())
        invariant ob_entries_part_matches_label(entries.view())
        decreases end
    {
        Steps::tick(1u64);
        end -= 1usize;
        entries.swap(0usize, end);
        sift_down_ob_entries(entries, 0usize, end);
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `ModelView` always advertises the stable, versioned tier.
#[simp]
pub law model_view_is_stable(v: &ModelView)
    ensures v.stability_tier().is_stable()
    by crush([ModelView::stability_tier::ensures(v)]);

/// Every `ObStatus` prints as a non-empty canonical status word and NEVER bare `"verified"`.
#[simp]
pub law ob_status_str_nonempty(st: ObStatus)
    ensures !st.as_str().is_empty() && st.as_str() != "verified"
    by crush([ObStatus::as_str]);

/// Any kernel-checked status is closed (`is_kernel_checked ==> is_closed`).
#[simp]
pub law ob_status_kernel_checked_is_closed(st: ObStatus)
    requires st.is_kernel_checked()
    ensures st.is_closed()
    by crush([ObStatus::is_kernel_checked, ObStatus::is_closed, ObStatus::tag]);

/// Resident-server edit-loop status never satisfies a counted per-commit or nightly gate.
#[simp]
pub law ob_status_resident_not_counted_gate()
    ensures !ObStatus::LearnLeanResident.satisfies_counted_gate()
        && ObStatus::LearnLean.satisfies_counted_gate()
        && ObStatus::Release.satisfies_counted_gate()
    by crush([ObStatus::satisfies_counted_gate]);

/// `ObStatus::from_leaf_status` round-trips cleanly back through `to_leaf_status`.
#[simp]
pub law ob_status_leaf_roundtrip(st: LeafStatus)
    ensures ObStatus::from_leaf_status(st).to_leaf_status() == st
    by crush([ObStatus::from_leaf_status, ObStatus::to_leaf_status]);
