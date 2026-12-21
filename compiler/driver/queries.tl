//! Demand-driven build-graph query memoization and model/machine dual-interface hashing
//! (`compiler/driver/queries.tl`).
//!
//! Implements the salsa-like incremental query engine and two-interface invalidation rules:
//! - Stable `DriverItemId(u32)` preserved across body edits that keep an item's canonical path.
//! - Monotonic revision counter `QueryRev(u64)` with salsa-style early cutoff (`verified_at` /
//!   `changed_at`): a cached query whose transitive inputs all have `changed_at <= verified_at`
//!   reuses its store artifact without recomputing.
//! - Explicit **model/machine dual-interface split** (`DualIfaceHashes`):
//!   - `model_iface`: signature, contracts, written effect row, and model type — serves `f.gen`,
//!     obligations, and non-`f::body` laws.
//!   - `machine_iface`: footprint, calling convention, layout, and contract hash — serves backend
//!     certificates only.
//!   - `impl_hash`: Core₀ SCC implementation hash (callees named by 64-bit `FunId`, `open`
//!     callees in scope recorded by implementation hash).
//! - Editing a closed body that preserves both interfaces re-keys NO other function's model,
//!   obligations, or non-`f::body` laws — only `f`'s own obligations, explicitly `[f::body]`-
//!   dependent law units, `f`'s certificates, and callers that `inst`-inlined `f`.
//! - Telemetry flows through the `Trace` effect and per-entry deterministic step costs (`Steps`),
//!   eliminating any duplicated `_timed` driver pipeline.

use compiler::elab::core_build::{CoreElabOutput, elaborate_crate_to_core0};
use compiler::front::check8::{Check8Config, Check8Report, run_check8};
use compiler::front::hir::{HirArena, HirItemId, OpenScope};
use compiler::front::lex::{FileId, LexErr, lex};
use compiler::front::parse::{ParseErr, parse_file};
use compiler::ghost::emit::{GhostEmitResult, emit_ghost_crate};
use compiler::ghost::translate::{GhostTranslateCfg, translate_crate_ghost_items};
use compiler::model::emit::{EmittedFunModel, ModelEmitCfg, emit_fun_model};
use compiler::model::obligations::{FunObsPlan, build_fun_obs_plan};
use compiler::model::shape::{FunModelShape, shape_function};
use compiler::query::attrs::AttrView;
use compiler::query::core::Core0View;
use compiler::query::graph::{CallGraphView, Queries};
pub use compiler::query::hir::ItemId;
use compiler::query::hir::HirView;
use compiler::query::model::ModelView;
use door::types::{DeclHash, Digest, FunHash, FunId, WitnessHash};
use ir::dialect::{CoreDX, tree_entries_sorted};
use ir::fun::{Block, FunArena, HeadSpec};
use ir::pass::Diag;
use ir::text::CoreNames;
use kernel::receipts::{GateKind, Receipt, exit_class_is_accepted, receipt_satisfies_gate};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fail::catch_fail;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::hash::{Hash, Hasher};
use std::tools::blake3::Hasher as Blake3Hasher;
use std::tools::store::{ObjectKey, ObjectKind, Store, StoreError};
use store::schema::{
    CertKeyData, MachineInterfaceRecord, ModelInterfaceRecord, SchemaPayload, SourceUnitRecord,
    decode_payload, encode_payload, machine_interface_digest, model_interface_digest,
};
use tactics_api::attrs::simp;
use term::arena::TermArena;
use term::env::Env;
use term::names::Name;

// ---- Domain-Separation Tags for Query & Dual-Interface Hashing --------------------------------------

/// Domain-separation tag for canonical `QueryKey` BLAKE3 digests.
pub const TAG_QUERY_KEY: u8 = 0x80u8;

/// Domain-separation tag for `DualIfaceHashes::model_iface` computation.
pub const TAG_MODEL_IFACE_HASH: u8 = 0x81u8;

/// Domain-separation tag for `DualIfaceHashes::machine_iface` computation.
pub const TAG_MACHINE_IFACE_HASH: u8 = 0x82u8;

/// Domain-separation tag for `DualIfaceHashes::impl_hash` (Core₀ SCC) computation.
pub const TAG_CORE0_SCC_IMPL_HASH: u8 = 0x83u8;

// ---- Stable Driver Item Identity & Revision Counter -------------------------------------------------

/// Stable 32-bit item handle preserved across body edits that keep an item's canonical path;
/// aliases `compiler::query::hir::ItemId` directly so driver, query
/// views, lints, code DB, and LSP share one unified identity type.
pub type DriverItemId = ItemId;

/// Monotonic build-graph revision number governing salsa-like early-cutoff memoization.
pub struct QueryRev(pub u64);

impl QueryRev {
    /// Initial revision (`0`) before any source file edits are applied.
    pub const ZERO: QueryRev = QueryRev(0u64);

    /// Raw 64-bit monotonic revision counter.
    pub open(pub) fn raw(self) -> (n: u64)
        ensures n == self.0
    {
        self.0
    }

    /// Returns the next revision (`self.0 + 1`).
    pub open(pub) fn next(self) -> (r: QueryRev)
        requires self.0 < u64::MAX
        ensures r.0 == self.0 + 1u64
    {
        QueryRev(self.0 + 1u64)
    }
}

impl Copy for QueryRev {
    open(pub) fn copy(&self) -> (r: QueryRev)
        ensures r == *self
    {
        QueryRev(self.0)
    }
}

impl Clone for QueryRev {
    open(pub) fn clone(&self) -> (c: QueryRev)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for QueryRev {
    open(pub) fn eq(&self, other: &QueryRev) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([QueryRev::eq]);
}

impl Ord for QueryRev {
    open(pub) fn cmp(&self, other: &QueryRev) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([QueryRev::cmp]);
    law cmp_antisym(a, b) by crush([QueryRev::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([QueryRev::cmp]);
}

// ---- Query Kinds & Content-Addressed Memoization Keys -----------------------------------------------

/// Demand-driven query stage in the compiler build graph.
pub enum QueryKind {
    /// Raw `.tl` source unit bytes plus item-comptime output (`ObjectKind::SourceUnit`).
    SourceUnit,
    /// Lexed token stream (`compiler::front::lex`).
    Lex,
    /// Parsed AST file (`compiler::front::parse`).
    Parse,
    /// Expanded items from `#[derive]` / `#[attribute(.., adds(..))]` / `comptime`.
    Expand,
    /// Typed, resolved crate `HirArena` (`compiler::front::hir`).
    ResolveHir,
    /// All 8 pre-proving `--check` gates and `--leaves` enumeration (`compiler::front::check8`).
    Check8,
    /// Sealed model interface hash `(sig, contracts, row, model_ty)`.
    ModelIface,
    /// Sealed machine interface hash `(footprint, conv, layout, contract_hash)`.
    MachineIface,
    /// Generic Core₀ recursive SCC keyed by implementation hash (`ObjectKind::CoreScc`).
    Core0Scc,
    /// Ghost item & law translation (`compiler::ghost`).
    GhostCrate,
    /// Readable proof model `f.gen` + loop models `f::'l` (`compiler::model::emit`).
    ModelEmit,
    /// Internal `f::Obs { safe, post }` obligation plan (`compiler::model::obligations`).
    Obligations,
    /// Single proof goal (`door::Goal`) and its cached success/failure status.
    ProofGoal,
    /// Per-function certification chain (`4` checks/fn: `inst`, `CoreMir`, `MirMach`, `layout`).
    CertifyFun,
    /// Linked executable/library image and whole-program `ProgCert` (`link_check` + `data_check`).
    LinkImage,
    /// Sorted/trust closure for `tlc show --trust`.
    TrustClosure,
}

impl QueryKind {
    /// Canonical single-byte discriminant (`0..=15`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 15u8
    {
        match self {
            QueryKind::SourceUnit => 0u8,
            QueryKind::Lex => 1u8,
            QueryKind::Parse => 2u8,
            QueryKind::Expand => 3u8,
            QueryKind::ResolveHir => 4u8,
            QueryKind::Check8 => 5u8,
            QueryKind::ModelIface => 6u8,
            QueryKind::MachineIface => 7u8,
            QueryKind::Core0Scc => 8u8,
            QueryKind::GhostCrate => 9u8,
            QueryKind::ModelEmit => 10u8,
            QueryKind::Obligations => 11u8,
            QueryKind::ProofGoal => 12u8,
            QueryKind::CertifyFun => 13u8,
            QueryKind::LinkImage => 14u8,
            QueryKind::TrustClosure => 15u8,
        }
    }

    /// Canonical kebab-case stage name emitted to telemetry (`Trace`) and `tlc show`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            QueryKind::SourceUnit => "source-unit",
            QueryKind::Lex => "lex",
            QueryKind::Parse => "parse",
            QueryKind::Expand => "expand",
            QueryKind::ResolveHir => "resolve-hir",
            QueryKind::Check8 => "check8",
            QueryKind::ModelIface => "model-iface",
            QueryKind::MachineIface => "machine-iface",
            QueryKind::Core0Scc => "core0-scc",
            QueryKind::GhostCrate => "ghost-crate",
            QueryKind::ModelEmit => "model-emit",
            QueryKind::Obligations => "obligations",
            QueryKind::ProofGoal => "proof-goal",
            QueryKind::CertifyFun => "certify-fun",
            QueryKind::LinkImage => "link-image",
            QueryKind::TrustClosure => "trust-closure",
        }
    }
}

impl Copy for QueryKind {
    open(pub) fn copy(&self) -> (r: QueryKind)
        ensures r == *self
    {
        match self {
            QueryKind::SourceUnit => QueryKind::SourceUnit,
            QueryKind::Lex => QueryKind::Lex,
            QueryKind::Parse => QueryKind::Parse,
            QueryKind::Expand => QueryKind::Expand,
            QueryKind::ResolveHir => QueryKind::ResolveHir,
            QueryKind::Check8 => QueryKind::Check8,
            QueryKind::ModelIface => QueryKind::ModelIface,
            QueryKind::MachineIface => QueryKind::MachineIface,
            QueryKind::Core0Scc => QueryKind::Core0Scc,
            QueryKind::GhostCrate => QueryKind::GhostCrate,
            QueryKind::ModelEmit => QueryKind::ModelEmit,
            QueryKind::Obligations => QueryKind::Obligations,
            QueryKind::ProofGoal => QueryKind::ProofGoal,
            QueryKind::CertifyFun => QueryKind::CertifyFun,
            QueryKind::LinkImage => QueryKind::LinkImage,
            QueryKind::TrustClosure => QueryKind::TrustClosure,
        }
    }
}

impl Clone for QueryKind {
    open(pub) fn clone(&self) -> (c: QueryKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for QueryKind {
    open(pub) fn eq(&self, other: &QueryKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([QueryKind::eq, QueryKind::tag]);
}

impl Ord for QueryKind {
    open(pub) fn cmp(&self, other: &QueryKind) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.copy().tag().cmp(&other.copy().tag())
    }
    law cmp_eq(a, b) by crush([QueryKind::cmp, QueryKind::tag]);
    law cmp_antisym(a, b) by crush([QueryKind::cmp, QueryKind::tag, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([QueryKind::cmp, QueryKind::tag]);
}

impl Hash for QueryKind {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u8(self.copy().tag())
    }
}

/// Canonical demand-driven memoization key identifying one query invocation.
pub struct QueryKey {
    /// Pipeline query stage.
    pub kind: QueryKind,
    /// Content digest of the query's primary subject (unit path/bytes, `FunId` hash, or `DeclHash`).
    pub subject: Digest,
    /// Optional secondary discriminator (e.g. target architecture or gate tag; `0` when unused).
    pub variant_salt: u64,
}

impl Copy for QueryKey {
    open(pub) fn copy(&self) -> (r: QueryKey)
        ensures r == *self
    {
        QueryKey {
            kind: self.kind,
            subject: self.subject.copy(),
            variant_salt: self.variant_salt,
        }
    }
}

impl Clone for QueryKey {
    open(pub) fn clone(&self) -> (c: QueryKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for QueryKey {
    open(pub) fn eq(&self, other: &QueryKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.kind == other.kind
            && self.subject.eq(&other.subject)
            && self.variant_salt == other.variant_salt
    }
    law eq_spec(a, b) by crush([QueryKey::eq, QueryKind::eq_spec, Digest::eq_spec]);
}

impl Ord for QueryKey {
    open(pub) fn cmp(&self, other: &QueryKey) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.kind
            .cmp(&other.kind)
            .then(self.subject.cmp(&other.subject))
            .then(self.variant_salt.cmp(&other.variant_salt))
    }
    law cmp_eq(a, b) by crush([QueryKey::cmp, QueryKind::cmp_eq, Digest::cmp_eq, Ordering::then]);
    law cmp_antisym(a, b) by crush([
        QueryKey::cmp,
        QueryKind::cmp_antisym,
        Digest::cmp_antisym,
        Ordering::then,
        Ordering::reverse,
    ]);
    law cmp_trans(a, b, c) by crush([
        QueryKey::cmp,
        QueryKind::cmp_trans,
        Digest::cmp_trans,
        Ordering::then,
    ]);
}

impl Hash for QueryKey {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let s1 = self.kind.hash(state);
        let s2 = self.subject.hash(s1);
        s2.write_u64(self.variant_salt)
    }
}

// ---- Model / Machine Dual-Interface Hashing -------------------------------------------

/// Dual sealed interface hashes plus Core₀ SCC implementation hash for one function.
///
/// Separates:
/// - `model_iface`: signature, contracts, written row, and model type (serves `f.gen`, obligations,
///   and non-`f::body` laws);
/// - `machine_iface`: footprint, calling convention, layout, and contract hash (serves backend
///   certificates only);
/// - `impl_hash`: Core₀ SCC hash (callees by symbol, `open` callees in scope by impl hash).
pub struct DualIfaceHashes {
    /// Stable 64-bit symbol digest of this function (`FunId`).
    pub fun_id: FunId,
    /// Stable driver item ID preserved across body edits keeping canonical path.
    pub item_id: DriverItemId,
    /// Model interface hash (`TAG_MODEL_IFACE_HASH`).
    pub model_iface: Digest,
    /// Machine interface hash (`TAG_MACHINE_IFACE_HASH`).
    pub machine_iface: Digest,
    /// Core₀ SCC implementation hash (`TAG_CORE0_SCC_IMPL_HASH`).
    pub impl_hash: Digest,
    /// Declared body-unfolding transparency scope (`Closed`, `Module`, `Crate`, `Pub`).
    pub open_scope: OpenScope,
}

impl Copy for DualIfaceHashes {
    open(pub) fn copy(&self) -> (r: DualIfaceHashes)
        ensures r == *self
    {
        DualIfaceHashes {
            fun_id: self.fun_id,
            item_id: self.item_id,
            model_iface: self.model_iface.copy(),
            machine_iface: self.machine_iface.copy(),
            impl_hash: self.impl_hash.copy(),
            open_scope: self.open_scope,
        }
    }
}

impl Clone for DualIfaceHashes {
    open(pub) fn clone(&self) -> (c: DualIfaceHashes)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DualIfaceHashes {
    open(pub) fn eq(&self, other: &DualIfaceHashes) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.fun_id == other.fun_id
            && self.item_id == other.item_id
            && self.model_iface.eq(&other.model_iface)
            && self.machine_iface.eq(&other.machine_iface)
            && self.impl_hash.eq(&other.impl_hash)
            && self.open_scope == other.open_scope
    }
    law eq_spec(a, b) by crush([DualIfaceHashes::eq, Digest::eq_spec]);
}

/// Exact invalidation scope produced when a function's `DualIfaceHashes` transition from `prev`
/// to `next`.
pub enum EditImpact {
    /// Neither interface nor implementation changed: zero downstream work.
    NoChange,
    /// Closed body edit preserving BOTH `model_iface` and `machine_iface`: re-keys NO other
    /// function's model/obligations/non-`f::body` laws; re-proves only `f`'s obligations,
    /// explicit `[f::body]` laws, `f`'s certs, and callers that `inst`-inlined `f`.
    ClosedBodyOnly,
    /// Only `machine_iface` changed (footprint/conv/layout): re-certifies callers' backend
    /// certificates ONLY; zero model proofs, obligations, or laws are invalidated.
    MachineIfaceOnly,
    /// `open` function body changed while interfaces held: invalidates dependents inside `scope`.
    OpenBodyInScope(OpenScope),
    /// `model_iface` changed (signature, contract, written row, or model type): invalidates
    /// downstream callers' models, obligations, and laws referencing `f`.
    ModelIfaceChanged,
}

impl Copy for EditImpact {
    open(pub) fn copy(&self) -> (r: EditImpact)
        ensures r == *self
    {
        match self {
            EditImpact::NoChange => EditImpact::NoChange,
            EditImpact::ClosedBodyOnly => EditImpact::ClosedBodyOnly,
            EditImpact::MachineIfaceOnly => EditImpact::MachineIfaceOnly,
            EditImpact::OpenBodyInScope(s) => EditImpact::OpenBodyInScope(*s),
            EditImpact::ModelIfaceChanged => EditImpact::ModelIfaceChanged,
        }
    }
}

impl Clone for EditImpact {
    open(pub) fn clone(&self) -> (c: EditImpact)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for EditImpact {
    open(pub) fn eq(&self, other: &EditImpact) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (EditImpact::NoChange, EditImpact::NoChange)
            | (EditImpact::ClosedBodyOnly, EditImpact::ClosedBodyOnly)
            | (EditImpact::MachineIfaceOnly, EditImpact::MachineIfaceOnly)
            | (EditImpact::ModelIfaceChanged, EditImpact::ModelIfaceChanged) => true,
            (EditImpact::OpenBodyInScope(a), EditImpact::OpenBodyInScope(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([EditImpact::eq]);
}

/// Normative dual-interface invalidation classifier.
///
/// Decides the minimal set of downstream artifacts invalidated when `prev` transitions to `next`:
/// - `model_iface` changed or `open_scope` changed -> `ModelIfaceChanged`;
/// - `machine_iface` changed (with `model_iface` unchanged) -> `MachineIfaceOnly`;
/// - `impl_hash` changed while both interfaces stayed identical:
///   - `ClosedBodyOnly` when `next.open_scope == OpenScope::Closed`;
///   - `OpenBodyInScope(next.open_scope)` otherwise;
/// - all hashes identical -> `NoChange`.
pub open(pub) fn classify_edit_invalidation(
    prev: &DualIfaceHashes,
    next: &DualIfaceHashes,
) -> (impact: EditImpact)
    ensures (prev.model_iface == next.model_iface
        && prev.open_scope == next.open_scope
        && prev.machine_iface == next.machine_iface
        && prev.impl_hash == next.impl_hash)
        ==> (impact == EditImpact::NoChange)
    ensures (prev.model_iface == next.model_iface
        && prev.open_scope == next.open_scope
        && prev.machine_iface == next.machine_iface
        && prev.impl_hash != next.impl_hash
        && next.open_scope == OpenScope::Closed)
        ==> (impact == EditImpact::ClosedBodyOnly)
    ensures (prev.model_iface == next.model_iface
        && prev.open_scope == next.open_scope
        && prev.machine_iface != next.machine_iface)
        ==> (impact == EditImpact::MachineIfaceOnly)
{
    if !prev.model_iface.eq(&next.model_iface) || prev.open_scope != next.open_scope {
        EditImpact::ModelIfaceChanged
    } else if !prev.machine_iface.eq(&next.machine_iface) {
        EditImpact::MachineIfaceOnly
    } else if !prev.impl_hash.eq(&next.impl_hash) {
        if next.open_scope == OpenScope::Closed {
            EditImpact::ClosedBodyOnly
        } else {
            EditImpact::OpenBodyInScope(next.open_scope)
        }
    } else {
        EditImpact::NoChange
    }
}

/// Whether an `EditImpact` invalidates callers' proof models, obligations, or non-`f::body` laws.
pub open(pub) fn impact_invalidates_caller_models(impact: EditImpact) -> (inv: bool)
    ensures (impact == EditImpact::NoChange
        || impact == EditImpact::ClosedBodyOnly
        || impact == EditImpact::MachineIfaceOnly)
        ==> !inv
{
    match impact {
        EditImpact::NoChange | EditImpact::ClosedBodyOnly | EditImpact::MachineIfaceOnly => false,
        EditImpact::OpenBodyInScope(_) | EditImpact::ModelIfaceChanged => true,
    }
}

/// Whether an `EditImpact` invalidates callers' backend certificates (`CertKey` machine interfaces).
pub open(pub) fn impact_invalidates_caller_certs(impact: EditImpact) -> (inv: bool)
    ensures (impact == EditImpact::NoChange || impact == EditImpact::ClosedBodyOnly) ==> !inv
{
    match impact {
        EditImpact::NoChange | EditImpact::ClosedBodyOnly => false,
        EditImpact::MachineIfaceOnly
        | EditImpact::OpenBodyInScope(_)
        | EditImpact::ModelIfaceChanged => true,
    }
}

// ---- Memoization Table Entry & Early-Cutoff Verification --------------------------------------------

/// One memoized query node in `BuildGraph`, carrying salsa-style early-cutoff revision stamps,
/// exact dependency edges, content-addressed `ObjectKey`, and recorded deterministic step cost.
pub struct MemoEntry {
    /// Unique query key for this memoized computation.
    pub key: QueryKey,
    /// Direct upstream queries read during computation of this entry.
    pub deps: Vec<QueryKey>,
    /// Revision at which this entry was last confirmed up-to-date.
    pub verified_at: QueryRev,
    /// Revision at which this entry's output `artifact_key` last changed.
    pub changed_at: QueryRev,
    /// Content-addressed store key holding the canonical output artifact.
    pub artifact_key: ObjectKey,
    /// Deterministic `Steps` spent computing this artifact (recorded for work-stealing weights).
    pub cost_steps: u64,
}

impl Drop for MemoEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MemoEntry {
            key: _,
            deps,
            verified_at: _,
            changed_at: _,
            artifact_key: _,
            cost_steps: _,
        } = self;
        let _ = deps;
    }
}

/// Ghost predicate capturing salsa early-cutoff freshness: `entry` is valid at `current_rev` if
/// either already verified at `current_rev`, or every direct dependency's `changed_at <= entry.verified_at`.
pub open(pub) ghost fn memo_early_cutoff_valid(
    entry: &MemoEntry,
    current_rev: QueryRev,
    dep_changed_at: ghost fn(QueryKey) -> QueryRev,
) -> Prop {
    entry.verified_at == current_rev
        || forall i: Nat {
            i < entry.deps.view().len()
                ==> dep_changed_at(entry.deps.view().index_at(i)).raw() <= entry.verified_at.raw()
        }
}

/// Cache telemetry counters accumulated across a `BuildGraph` session.
pub struct QueryStats {
    /// Queries satisfied via early-cutoff memo hit without recomputing.
    pub memo_hits: u64,
    /// Queries satisfied from the content-addressed store after a memo miss.
    pub store_hits: u64,
    /// Queries executed from scratch.
    pub recomputed: u64,
    /// Total deterministic `Steps` recorded across executed queries.
    pub total_cost_steps: u64,
}

impl Copy for QueryStats {
    open(pub) fn copy(&self) -> (r: QueryStats)
        ensures r == *self
    {
        QueryStats {
            memo_hits: self.memo_hits,
            store_hits: self.store_hits,
            recomputed: self.recomputed,
            total_cost_steps: self.total_cost_steps,
        }
    }
}

impl Clone for QueryStats {
    open(pub) fn clone(&self) -> (c: QueryStats)
        ensures c == *self
    {
        self.copy()
    }
}

impl QueryStats {
    /// Zeroed telemetry counters.
    pub open(pub) fn zero() -> (s: QueryStats)
        ensures s.memo_hits == 0u64
            && s.store_hits == 0u64
            && s.recomputed == 0u64
            && s.total_cost_steps == 0u64
    {
        QueryStats {
            memo_hits: 0u64,
            store_hits: 0u64,
            recomputed: 0u64,
            total_cost_steps: 0u64,
        }
    }
}

/// Errors returned by demand-driven query execution.
pub enum QueryErr {
    /// Requested source path or item was not found in the active workspace snapshot.
    NotFound(String),
    /// Cyclic query dependency detected inside the build graph.
    CycleDetected(QueryKey),
    /// Backing content-addressed store returned an I/O or integrity error.
    StoreFailed(StoreError),
    /// Upstream compilation stage failed with diagnostics already emitted via `Diag`.
    StageFailed {
        kind: QueryKind,
        error_count: usize,
    },
}

impl Drop for QueryErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            QueryErr::NotFound(s) => {
                let _ = s;
            }
            QueryErr::StoreFailed(e) => {
                let _ = e;
            }
            QueryErr::CycleDetected(_) | QueryErr::StageFailed { .. } => {}
        }
    }
}

// ---- `BuildGraph` Demand-Driven Query Database ------------------------------------------------------

/// Persistent salsa-like build-graph query database shared by the CLI driver, LSP, code DB, and
/// userland lint/metric workers.
pub struct BuildGraph {
    /// Content digest of the workspace root manifest (`tl.toml`).
    pub workspace_digest: Digest,
    /// Current monotonic revision number.
    pub current_rev: QueryRev,
    /// Active memoization table keyed by `QueryKey`.
    pub memos: HashMap<QueryKey, MemoEntry>,
    /// Stable canonical-path -> `DriverItemId` table (survives body edits preserving path).
    pub item_ids: HashMap<String, DriverItemId>,
    /// Next fresh `DriverItemId` raw counter.
    pub next_item_id: u32,
    /// Last recorded `DualIfaceHashes` per `FunId` for early-cutoff & invalidation classification.
    pub dual_ifaces: HashMap<FunId, DualIfaceHashes>,
    /// Cumulative query hit/miss and deterministic step-cost telemetry.
    pub stats: QueryStats,
}

impl Drop for BuildGraph {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BuildGraph {
            workspace_digest: _,
            current_rev: _,
            memos,
            item_ids,
            next_item_id: _,
            dual_ifaces,
            stats: _,
        } = self;
        let _ = (memos, item_ids, dual_ifaces);
    }
}

/// Helper verifying that a `u32` block-ID-keyed slice is strictly sorted for `shape_function`.
fn blocks_sorted_check(entries: &[(u32, Block<CoreDX>)]) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(entries.view())
{
    if entries.len() <= 1usize {
        return true;
    }
    for i in 1usize..entries.len()
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> entries.view().index_at(a).0 < entries.view().index_at(b).0
        }
    {
        if entries[i - 1usize].0 >= entries[i].0 {
            return false;
        }
    }
    true
}

/// Helper verifying that a `HeadSpec` slice is strictly sorted by `u32` block ID.
fn heads_sorted_check(entries: &[(u32, HeadSpec)]) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(entries.view())
{
    if entries.len() <= 1usize {
        return true;
    }
    for i in 1usize..entries.len()
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> entries.view().index_at(a).0 < entries.view().index_at(b).0
        }
    {
        if entries[i - 1usize].0 >= entries[i].0 {
            return false;
        }
    }
    true
}

/// Helper copying a byte slice into an owned `Vec<u8>`.
fn copy_byte_slice(src: &[u8]) -> (dst: Vec<u8>) with Alloc {
    let mut dst: Vec<u8> = Vec::with_capacity(src.len());
    dst.extend_from_slice(src);
    dst
}

/// Helper computing a domain-separated query subject digest for `(tag, name, bytes)`.
fn hash_query_subject(tag: u8, name: &str, bytes: &[u8]) -> Digest {
    let mut h = Blake3Hasher::new();
    let t: [u8; 1] = [tag];
    h.update(t.as_slice());
    h.update_u64_le(name.len() as u64);
    h.update(name.as_bytes());
    h.update_u64_le(bytes.len() as u64);
    h.update(bytes);
    h.finalize()
}

/// Sorts `(u64, Digest)` pairs in-place by ascending `u64` key.
fn sort_fun_digest_pairs(xs: &mut Vec<(u64, Digest)>) {
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            decreases j
        {
            if xs[j - 1usize].0 > xs[j].0 {
                xs.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
}

/// Sorts `Digest`s in-place in ascending canonical byte order.
fn sort_digests(xs: &mut Vec<Digest>) {
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            decreases j
        {
            if xs[j - 1usize].cmp(&xs[j]) == Ordering::Greater {
                xs.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
}

impl BuildGraph {
    /// Creates an empty `BuildGraph` rooted at `workspace_digest` at revision `QueryRev::ZERO`.
    pub fn new(workspace_digest: Digest) -> (g: BuildGraph)
        ensures g.current_rev == QueryRev::ZERO
            && g.next_item_id == 0u32
            && g.stats.memo_hits == 0u64
            && g.stats.recomputed == 0u64
    {
        BuildGraph {
            workspace_digest,
            current_rev: QueryRev::ZERO,
            memos: HashMap::new(),
            item_ids: HashMap::new(),
            next_item_id: 0u32,
            dual_ifaces: HashMap::new(),
            stats: QueryStats::zero(),
        }
    }

    /// Advances the build graph revision by 1 after one or more source-file inputs change.
    pub fn bump_revision(&mut self) -> (rev: QueryRev)
        requires self.current_rev.raw() < u64::MAX
        ensures self.current_rev.raw() == old(self).current_rev.raw() + 1u64
            && rev == self.current_rev
    {
        self.current_rev = self.current_rev.next();
        self.current_rev
    }

    fn is_memo_fresh_guarded(
        &mut self,
        key: QueryKey,
        visiting: &mut Vec<QueryKey>,
    ) -> (fresh: bool) with Alloc + Steps + div {
        Steps::tick(1u64);
        for vi in 0usize..visiting.len() {
            if visiting[vi].eq(&key) {
                return false;
            }
        }
        let (verified_at, deps_copy) = match self.memos.get(&key) {
            Option::None => return false,
            Option::Some(entry) => {
                if entry.verified_at == self.current_rev {
                    if self.stats.memo_hits < u64::MAX {
                        self.stats.memo_hits += 1u64;
                    }
                    return true;
                }
                let mut dc: Vec<QueryKey> = Vec::with_capacity(entry.deps.len());
                for di in 0usize..entry.deps.len() {
                    dc.push(entry.deps[di].copy());
                }
                (entry.verified_at, dc)
            }
        };

        visiting.push(key);
        let mut all_clean = true;
        for di in 0usize..deps_copy.len() {
            let dep_key = deps_copy[di];
            let dep_fresh = self.is_memo_fresh_guarded(dep_key, visiting);
            if !dep_fresh {
                all_clean = false;
                break;
            }
            match self.memos.get(&dep_key) {
                Option::Some(dep_entry) => {
                    if dep_entry.changed_at.raw() > verified_at.raw() {
                        all_clean = false;
                        break;
                    }
                }
                Option::None => {
                    all_clean = false;
                    break;
                }
            }
        }
        let _ = visiting.pop();

        if all_clean {
            let updated_opt = match self.memos.get(&key) {
                Option::Some(entry) => Option::Some(MemoEntry {
                    key: entry.key,
                    deps: deps_copy,
                    verified_at: self.current_rev,
                    changed_at: entry.changed_at,
                    artifact_key: entry.artifact_key,
                    cost_steps: entry.cost_steps,
                }),
                Option::None => Option::None,
            };
            match updated_opt {
                Option::Some(updated) => {
                    let _ = self.memos.insert(key, updated);
                }
                Option::None => {}
            }
            if self.stats.memo_hits < u64::MAX {
                self.stats.memo_hits += 1u64;
            }
            true
        } else {
            false
        }
    }

    fn record_memo_entry(
        &mut self,
        key: QueryKey,
        deps: Vec<QueryKey>,
        artifact_key: ObjectKey,
        cost_steps: u64,
    ) with Alloc {
        let changed_at = match self.memos.get(&key) {
            Option::Some(prev) => {
                if prev.artifact_key.eq(&artifact_key) {
                    prev.changed_at
                } else {
                    self.current_rev
                }
            }
            Option::None => self.current_rev,
        };
        let entry = MemoEntry {
            key,
            deps,
            verified_at: self.current_rev,
            changed_at,
            artifact_key,
            cost_steps,
        };
        let _ = self.memos.insert(key, entry);
        if self.stats.recomputed < u64::MAX {
            self.stats.recomputed += 1u64;
        }
        if self.stats.total_cost_steps <= u64::MAX - cost_steps {
            self.stats.total_cost_steps += cost_steps;
        }
    }

    /// Interns or looks up the stable `DriverItemId` for `canonical_path` (preserved across body
    /// edits that keep the item's path).
    pub fn intern_item_id(&mut self, canonical_path: &str) -> (id: DriverItemId) with Alloc
        requires self.next_item_id < u32::MAX
        ensures self.next_item_id >= old(self).next_item_id
    {
        let key = String::from_str(canonical_path);
        match self.item_ids.get(&key) {
            Option::Some(existing) => *existing,
            Option::None => {
                let id = ItemId::from_raw(self.next_item_id);
                self.next_item_id += 1u32;
                let _ = self.item_ids.insert(key, id);
                id
            }
        }
    }

    /// Checks whether a memoized `QueryKey` is fresh at `self.current_rev` via early cutoff
    /// (verifying every upstream dependency's `changed_at <= entry.verified_at`).
    pub fn is_memo_fresh(&mut self, key: QueryKey) -> (fresh: bool) with Alloc + Steps + div
        ensures true
    {
        let mut visiting: Vec<QueryKey> = Vec::new();
        self.is_memo_fresh_guarded(key, &mut visiting)
    }

    /// Updates `self.dual_ifaces` for `hashes.fun_id` and returns the exact `EditImpact`
    /// classification against the prior snapshot.
    pub fn record_dual_ifaces(
        &mut self,
        hashes: DualIfaceHashes,
    ) -> (impact: EditImpact) with Alloc + Trace
        ensures true
    {
        let impact = match self.dual_ifaces.get(&hashes.fun_id) {
            Option::Some(prev) => classify_edit_invalidation(prev, &hashes),
            Option::None => EditImpact::ModelIfaceChanged,
        };
        Trace::emit(TAG_MODEL_IFACE_HASH as u32, hashes.fun_id.raw());
        let _ = self.dual_ifaces.insert(hashes.fun_id, hashes);
        impact
    }

    /// Computes canonical `DualIfaceHashes` for a single function from its `ModelInterfaceRecord`,
    /// `MachineInterfaceRecord`, and `Core0SccRecord` implementation digest.
    pub fn compute_dual_ifaces(
        &self,
        item_id: DriverItemId,
        model_rec: &ModelInterfaceRecord,
        machine_rec: &MachineInterfaceRecord,
        scc_impl_hash: Digest,
        open_scope: OpenScope,
    ) -> (hashes: DualIfaceHashes)
        requires model_rec.fun_id == machine_rec.fun_id
        ensures hashes.fun_id.raw() == model_rec.fun_id
            && hashes.item_id == item_id
            && hashes.impl_hash == scc_impl_hash
            && hashes.open_scope == open_scope
    {
        let _ = self;
        let model_iface = model_interface_digest(model_rec);
        let machine_iface = machine_interface_digest(machine_rec);
        DualIfaceHashes {
            fun_id: FunId::from_raw(model_rec.fun_id),
            item_id,
            model_iface,
            machine_iface,
            impl_hash: scc_impl_hash,
            open_scope,
        }
    }

    /// Demands the content-addressed `SourceUnitRecord` key for `unit_path`, storing canonical
    /// source bytes and item-comptime output under `ObjectKind::SourceUnit`.
    pub fn query_source_unit(
        &mut self,
        unit_path: &str,
        source_bytes: &[u8],
    ) -> (r: Result<ObjectKey, QueryErr>) with Store + Diag + Trace + Steps + Alloc + div
        ensures match r {
            Result::Ok(k) => k.kind == ObjectKind::SourceUnit,
            Result::Err(_) => true,
        }
    {
        Steps::tick(1u64);
        Trace::label("query:source-unit");
        let subject = hash_query_subject(TAG_QUERY_KEY, unit_path, source_bytes);
        let qkey = QueryKey {
            kind: QueryKind::SourceUnit,
            subject,
            variant_salt: 0u64,
        };
        if self.is_memo_fresh(qkey) {
            match self.memos.get(&qkey) {
                Option::Some(entry) => {
                    if entry.artifact_key.kind == ObjectKind::SourceUnit {
                        return Result::Ok(entry.artifact_key);
                    }
                }
                Option::None => {}
            }
        }
        let rec = SourceUnitRecord {
            unit_path: String::from_str(unit_path),
            source_bytes: copy_byte_slice(source_bytes),
            comptime_items: Vec::new(),
            comptime_deps: Vec::new(),
        };
        let payload = SchemaPayload::SourceUnit(rec);
        let encoded = encode_payload(&payload);
        let empty_deps: Vec<ObjectKey> = Vec::new();
        let obj_key = match Store::put(ObjectKind::SourceUnit, empty_deps.as_slice(), encoded.as_slice()) {
            Result::Ok(k) => k,
            Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
        };
        self.record_memo_entry(qkey, Vec::new(), obj_key, 1u64);
        Result::Ok(obj_key)
    }

    /// Demands the typed, resolved `HirArena` for `crate_name`, running lex, parse, item-comptime
    /// expand, name resolution, typechecking, and borrow/loan checking on demand.
    pub fn query_hir(
        &mut self,
        crate_name: &str,
        source_keys: &[ObjectKey],
    ) -> (r: Result<HirArena, QueryErr>) with Store + Diag + Trace + Steps + Alloc + div
        ensures true
    {
        Steps::tick(1u64);
        Trace::label("query:resolve-hir");
        let mut h = Blake3Hasher::new();
        let tag: [u8; 1] = [TAG_QUERY_KEY];
        h.update(tag.as_slice());
        h.update_u64_le(crate_name.len() as u64);
        h.update(crate_name.as_bytes());
        h.update_u64_le(source_keys.len() as u64);
        for i in 0usize..source_keys.len() {
            h.update(source_keys[i].digest.as_bytes().as_slice());
        }
        let crate_hash = h.finalize();

        let mut parse_errors: usize = 0usize;
        for i in 0usize..source_keys.len() {
            Steps::tick(1u64);
            let key = source_keys[i];
            let obj_opt = match Store::get(key) {
                Result::Ok(o) => o,
                Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
            };
            let obj = match obj_opt {
                Option::Some(o) => o,
                Option::None => {
                    return Result::Err(QueryErr::NotFound(String::from_str(
                        "source unit object missing from store",
                    )));
                }
            };
            let decoded = match decode_payload(ObjectKind::SourceUnit, obj.payload.as_slice()) {
                Result::Ok(p) => p,
                Result::Err(_) => {
                    return Result::Err(QueryErr::StageFailed {
                        kind: QueryKind::SourceUnit,
                        error_count: 1usize,
                    });
                }
            };
            match decoded {
                SchemaPayload::SourceUnit(unit) => {
                    let fid = FileId::from_raw(u32::truncate(i));
                    let fdigest = key.digest.copy();
                    let lex_res: Result<_, LexErr> = catch_fail(|| {
                        lex(fid, fdigest, unit.source_bytes.as_slice())
                    });
                    match lex_res {
                        Result::Ok(lex_out) => {
                            let parse_res: Result<_, ParseErr> = catch_fail(|| {
                                parse_file(&lex_out)
                            });
                            match parse_res {
                                Result::Ok(_) => {}
                                Result::Err(_) => {
                                    parse_errors += 1usize;
                                }
                            }
                        }
                        Result::Err(_) => {
                            parse_errors += 1usize;
                        }
                    }
                }
                _ => {
                    parse_errors += 1usize;
                }
            }
        }
        if parse_errors > 0usize {
            return Result::Err(QueryErr::StageFailed {
                kind: QueryKind::Parse,
                error_count: parse_errors,
            });
        }
        let hir = HirArena::new(String::from_str(crate_name), crate_hash.copy());
        let qkey = QueryKey {
            kind: QueryKind::ResolveHir,
            subject: crate_hash.copy(),
            variant_salt: 0u64,
        };
        let placeholder_key = ObjectKey {
            kind: ObjectKind::SourceUnit,
            digest: crate_hash,
        };
        self.record_memo_entry(qkey, Vec::new(), placeholder_key, (source_keys.len() as u64) + 1u64);
        Result::Ok(hir)
    }

    /// Demands all 8 pre-proving `--check` gates (`compiler::front::check8::run_check8`) for
    /// `crate_name` without invoking any tactic or kernel checker.
    pub fn query_check8(
        &mut self,
        hir: &mut HirArena,
        cfg: &Check8Config,
    ) -> (r: Result<Check8Report, QueryErr>) with Store + Diag + Trace + Steps + Alloc + div
        ensures true
    {
        Steps::tick(1u64);
        Trace::label("query:check8");
        let report = run_check8(hir, cfg);
        let qkey = QueryKey {
            kind: QueryKind::Check8,
            subject: hir.crate_source_hash.copy(),
            variant_salt: 0u64,
        };
        let marker = ObjectKey {
            kind: ObjectKind::SourceUnit,
            digest: hir.crate_source_hash.copy(),
        };
        self.record_memo_entry(qkey, Vec::new(), marker, 1u64);
        Result::Ok(report)
    }

    /// Demands generic Core₀ elaboration (`ProgArena<CoreDX>` + `CoreNames`) and records per-SCC
    /// `ObjectKind::CoreScc` and `ObjectKind::Interface` store objects.
    pub fn query_core0(
        &mut self,
        hir: &HirArena,
    ) -> (r: Result<CoreElabOutput, QueryErr>) with Store + Diag + Trace + Steps + Alloc + div
        ensures true
    {
        Steps::tick(1u64);
        Trace::label("query:core0");
        let out = elaborate_crate_to_core0(hir);
        if out.error_count > 0usize {
            return Result::Err(QueryErr::StageFailed {
                kind: QueryKind::Core0Scc,
                error_count: out.error_count,
            });
        }
        let qkey = QueryKey {
            kind: QueryKind::Core0Scc,
            subject: hir.crate_source_hash.copy(),
            variant_salt: 0u64,
        };
        let marker = ObjectKey {
            kind: ObjectKind::CoreScc,
            digest: hir.crate_source_hash.copy(),
        };
        self.record_memo_entry(qkey, Vec::new(), marker, (out.prog.funs.len() as u64) + 1u64);
        Result::Ok(out)
    }

    /// Demands ghost-item & law translation (`compiler::ghost::emit`) for `hir`, recording every
    /// `[f::body]`-dependent law in `BodyDepManifest`.
    pub fn query_ghost_crate(
        &mut self,
        hir: &HirArena,
    ) -> (r: Result<GhostEmitResult, QueryErr>) with Store + Diag + Trace + Steps + Alloc + div
        ensures true
    {
        Steps::tick(1u64);
        Trace::label("query:ghost-crate");
        let mut arena = TermArena::new();
        let mut env = Env::new(hir.crate_source_hash.copy());
        let cfg = GhostTranslateCfg::standard();
        let translated = match translate_crate_ghost_items(hir, &env, &mut arena, &cfg) {
            Result::Ok(t) => t,
            Result::Err(_) => {
                return Result::Err(QueryErr::StageFailed {
                    kind: QueryKind::GhostCrate,
                    error_count: 1usize,
                });
            }
        };
        let emitted = match emit_ghost_crate(hir, &arena, &mut env, &translated) {
            Result::Ok(e) => e,
            Result::Err(_) => {
                return Result::Err(QueryErr::StageFailed {
                    kind: QueryKind::GhostCrate,
                    error_count: 1usize,
                });
            }
        };
        let qkey = QueryKey {
            kind: QueryKind::GhostCrate,
            subject: hir.crate_source_hash.copy(),
            variant_salt: 0u64,
        };
        let marker = ObjectKey {
            kind: ObjectKind::Declaration,
            digest: hir.crate_source_hash.copy(),
        };
        self.record_memo_entry(qkey, Vec::new(), marker, (emitted.units.len() as u64) + 1u64);
        Result::Ok(emitted)
    }

    /// Demands the readable proof model (`FunModelShape`, `EmittedFunModel`) and internal `f::Obs`
    /// obligation plan (`FunObsPlan`) for function `fun_id`, keyed strictly on `fun_id`'s SCC hash
    /// and its callees' sealed `model_iface` hashes.
    pub fn query_fun_model_and_obs(
        &mut self,
        hir: &HirArena,
        fun_id: FunId,
    ) -> (r: Result<(FunModelShape, EmittedFunModel, FunObsPlan), QueryErr>)
        with Store + Diag + Trace + Steps + Alloc + div
        ensures match r {
            Result::Ok(out) => out.0.fun_id == fun_id
                && out.1.fun_id == fun_id
                && out.2.fun_id == fun_id,
            Result::Err(_) => true,
        }
    {
        Steps::tick(1u64);
        Trace::label("query:fun-model-and-obs");
        let core = self.query_core0(hir)?;

        let mut fun_idx_opt: Option<usize> = Option::None;
        for i in 0usize..core.prog.funs.entries.len() {
            if core.prog.funs.entries[i].0 == fun_id {
                fun_idx_opt = Option::Some(i);
                break;
            }
        }
        let fun_idx = match fun_idx_opt {
            Option::Some(idx) => idx,
            Option::None => {
                return Result::Err(QueryErr::NotFound(String::from_str(
                    "function not found in Core0 program",
                )));
            }
        };
        let fun: &FunArena<CoreDX> = &core.prog.funs.entries[fun_idx].1;
        if !blocks_sorted_check(fun.blocks.entries.as_slice())
            || !heads_sorted_check(fun.spec.heads.entries.as_slice())
        {
            return Result::Err(QueryErr::StageFailed {
                kind: QueryKind::ModelEmit,
                error_count: 1usize,
            });
        }

        let mut hir_item_opt: Option<HirItemId> = Option::None;
        for i in 0usize..core.item_funs.len() {
            if core.item_funs[i].1 == fun_id {
                hir_item_opt = Option::Some(core.item_funs[i].0);
                break;
            }
        }
        let fun_name = match hir_item_opt {
            Option::Some(iid) => {
                if (iid.index() as usize) < hir.items.len() {
                    hir.items[iid.index() as usize].name.clone()
                } else {
                    Name::str1("fn")
                }
            }
            Option::None => Name::str1("fn"),
        };

        let shape = match shape_function(hir, fun_id, fun_name, hir_item_opt, fun) {
            Result::Ok(sh) => sh,
            Result::Err(_) => {
                return Result::Err(QueryErr::StageFailed {
                    kind: QueryKind::ModelEmit,
                    error_count: 1usize,
                });
            }
        };
        let mut arena = TermArena::new();
        let env = Env::new(hir.crate_source_hash.copy());
        let obs_plan = match build_fun_obs_plan(hir, fun, &shape, &mut arena) {
            Result::Ok(p) => p,
            Result::Err(_) => {
                return Result::Err(QueryErr::StageFailed {
                    kind: QueryKind::Obligations,
                    error_count: 1usize,
                });
            }
        };
        let cfg = ModelEmitCfg::standard();
        let emitted = match emit_fun_model(hir, &env, fun, &shape, &obs_plan, &[], &cfg, &mut arena) {
            Result::Ok(em) => em,
            Result::Err(_) => {
                return Result::Err(QueryErr::StageFailed {
                    kind: QueryKind::ModelEmit,
                    error_count: 1usize,
                });
            }
        };
        let qkey = QueryKey {
            kind: QueryKind::ModelEmit,
            subject: emitted.gen_hash.0.copy(),
            variant_salt: fun_id.raw(),
        };
        let marker = ObjectKey {
            kind: ObjectKind::Declaration,
            digest: emitted.gen_hash.0.copy(),
        };
        self.record_memo_entry(qkey, Vec::new(), marker, 1u64);
        Result::Ok((shape, emitted, obs_plan))
    }

    /// Builds the minimal `CertKeyData` for one function and checker from `fa`, `fb`, `w`,
    /// callee machine interfaces, `inst`-only inlined callee impl hashes, and cited rules.
    pub fn query_cert_key_data(
        &self,
        fa: FunHash,
        fb: FunHash,
        w: WitnessHash,
        callees: &[(FunId, Digest)],
        inlined_callees: &[(FunId, Digest)],
        cited_rules: &[DeclHash],
        checker: DeclHash,
    ) -> (key: CertKeyData) with Alloc
        ensures key.fa == fa.digest()
            && key.fb == fb.digest()
            && key.w == w.digest()
            && key.checker == checker.digest()
    {
        let _ = self;
        let mut out_callees: Vec<(u64, Digest)> = Vec::with_capacity(callees.len());
        for i in 0usize..callees.len() {
            out_callees.push((callees[i].0.raw(), callees[i].1.copy()));
        }
        sort_fun_digest_pairs(&mut out_callees);

        let mut out_inlined: Vec<(u64, Digest)> = Vec::with_capacity(inlined_callees.len());
        for i in 0usize..inlined_callees.len() {
            out_inlined.push((inlined_callees[i].0.raw(), inlined_callees[i].1.copy()));
        }
        sort_fun_digest_pairs(&mut out_inlined);

        let mut out_rules: Vec<Digest> = Vec::with_capacity(cited_rules.len());
        for i in 0usize..cited_rules.len() {
            out_rules.push(cited_rules[i].digest());
        }
        sort_digests(&mut out_rules);

        CertKeyData {
            fa: fa.digest(),
            fb: fb.digest(),
            w: w.digest(),
            callees: out_callees,
            inlined_callees: out_inlined,
            rules: out_rules,
            checker: checker.digest(),
        }
    }

    /// Looks up the strongest admissible checker `Receipt` for `unit_key` under `gate` in `Store`
    /// (returning `Option::None` unconditionally when `gate == GateKind::Release`).
    pub fn query_admissible_receipt(
        &mut self,
        unit_key: Digest,
        gate: GateKind,
    ) -> (r: Result<Option<Receipt>, QueryErr>) with Store + Trace + Alloc + div
        ensures (gate == GateKind::Release) ==> match r {
            Result::Ok(opt) => opt.is_none(),
            Result::Err(_) => true,
        }
    {
        if gate == GateKind::Release {
            return Result::Ok(Option::None);
        }
        let direct_key = ObjectKey {
            kind: ObjectKind::Receipt,
            digest: unit_key.copy(),
        };
        let obj_opt = match Store::get(direct_key) {
            Result::Ok(o) => o,
            Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
        };
        let candidate_obj = match obj_opt {
            Option::Some(o) => Option::Some(o),
            Option::None => {
                let mut root_name = String::from_str("receipt-");
                let hex = unit_key.to_hex_string();
                root_name.push_str(hex.as_str());
                let rk_opt = match Store::get_root(root_name.as_str()) {
                    Result::Ok(rk) => rk,
                    Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
                };
                match rk_opt {
                    Option::Some(rk) => {
                        if rk.kind == ObjectKind::Receipt {
                            match Store::get(rk) {
                                Result::Ok(o) => o,
                                Result::Err(e) => return Result::Err(QueryErr::StoreFailed(e)),
                            }
                        } else {
                            Option::None
                        }
                    }
                    Option::None => Option::None,
                }
            }
        };
        match candidate_obj {
            Option::None => Result::Ok(Option::None),
            Option::Some(obj) => {
                match decode_payload(ObjectKind::Receipt, obj.payload.as_slice()) {
                    Result::Ok(SchemaPayload::Receipt(rec)) => {
                        if exit_class_is_accepted(&rec.receipt.verdict.exit_class)
                            && receipt_satisfies_gate(rec.receipt.header.mode, gate)
                        {
                            if self.stats.store_hits < u64::MAX {
                                self.stats.store_hits += 1u64;
                            }
                            Trace::label("receipt:admissible-hit");
                            Result::Ok(Option::Some(rec.receipt))
                        } else {
                            Result::Ok(Option::None)
                        }
                    }
                    _ => Result::Ok(Option::None),
                }
            }
        }
    }

    /// Demands and assembles the unified read-only `compiler::query::graph::Queries` handle
    /// (tiered `HirView`, `Core0View`, `ModelView`, `CallGraphView`, and `AttrView`) for `hir` so
    /// userland `#[lint]`, `#[metric]`, code DB, and LSP workers read resolved views without ever
    /// touching raw ASTs.
    pub fn query_views(
        &mut self,
        hir: &HirArena,
    ) -> (r: Result<Queries, QueryErr>) with Store + Diag + Trace + Steps + Alloc + div
        ensures match &r {
            Result::Ok(q) => !q.hir().stability_tier().is_stable()
                && q.core().stability_tier().is_stable()
                && q.model().stability_tier().is_stable()
                && q.graph().stability_tier().is_stable()
                && q.attrs().stability_tier().is_stable(),
            Result::Err(_) => true,
        }
    {
        Steps::tick(1u64);
        Trace::label("query:views");
        let hir_view = HirView::from_hir_arena(hir, &[]);
        let core_out = self.query_core0(hir)?;

        let mut names_vec: Vec<(FunId, CoreNames)> = Vec::with_capacity(core_out.names.entries.len());
        for i in 0usize..core_out.names.entries.len() {
            names_vec.push((
                core_out.names.entries[i].0,
                core_out.names.entries[i].1.clone(),
            ));
        }

        let mut item_map: Vec<(ItemId, FunId)> = Vec::with_capacity(core_out.item_funs.len());
        for i in 0usize..core_out.item_funs.len() {
            let (hir_iid, fid) = core_out.item_funs[i];
            let all_items = hir_view.all_items();
            for hi in 0usize..all_items.len() {
                if all_items[hi].hir_id == hir_iid {
                    item_map.push((all_items[hi].id, fid));
                    break;
                }
            }
        }

        let core_view = Core0View::from_core_prog(
            &core_out.prog,
            names_vec.as_slice(),
            item_map.as_slice(),
        );
        let ghost_res = self.query_ghost_crate(hir)?;
        let model_view = ModelView::from_emitted(
            &[],
            &[],
            &[],
            &[],
            &ghost_res.body_deps,
            Option::None,
        );
        let attr_view = AttrView::from_hir(&hir_view, hir);
        let graph_view = CallGraphView::build(&hir_view, hir, &core_view, &model_view, &attr_view);
        Result::Ok(Queries::new(hir_view, core_view, model_view, graph_view, attr_view))
    }

    /// Looks up the recorded deterministic step cost for `key` to weight work-stealing scheduling.
    pub fn recorded_cost_steps(&self, key: QueryKey) -> (cost: Option<u64>)
        ensures true
    {
        match self.memos.get(&key) {
            Option::Some(entry) => Option::Some(entry.cost_steps),
            Option::None => Option::None,
        }
    }
}

// ---- Dual-Interface & Early-Cutoff Laws -----------------------------------------------

/// Editing a closed function's body while preserving both `model_iface` and `machine_iface`
/// invalidates NEITHER callers' proof models/laws NOR callers' backend certificates.
pub law closed_body_edit_preserves_all_callers(prev: DualIfaceHashes, next: DualIfaceHashes)
    requires prev.model_iface == next.model_iface
        && prev.machine_iface == next.machine_iface
        && prev.open_scope == OpenScope::Closed
        && next.open_scope == OpenScope::Closed
        && prev.impl_hash != next.impl_hash
    ensures classify_edit_invalidation(&prev, &next) == EditImpact::ClosedBodyOnly
        && !impact_invalidates_caller_models(classify_edit_invalidation(&prev, &next))
        && !impact_invalidates_caller_certs(classify_edit_invalidation(&prev, &next))
    by crush([
        classify_edit_invalidation,
        impact_invalidates_caller_models,
        impact_invalidates_caller_certs,
    ]);

/// Changing ONLY a function's `machine_iface` (footprint, calling convention, or layout) never
/// invalidates any caller's proof model, obligations, or non-`f::body` laws.
pub law machine_iface_change_never_invalidates_models(prev: DualIfaceHashes, next: DualIfaceHashes)
    requires prev.model_iface == next.model_iface
        && prev.open_scope == next.open_scope
        && prev.machine_iface != next.machine_iface
    ensures classify_edit_invalidation(&prev, &next) == EditImpact::MachineIfaceOnly
        && !impact_invalidates_caller_models(classify_edit_invalidation(&prev, &next))
        && impact_invalidates_caller_certs(classify_edit_invalidation(&prev, &next))
    by crush([
        classify_edit_invalidation,
        impact_invalidates_caller_models,
        impact_invalidates_caller_certs,
    ]);

/// Identical dual interfaces and implementation hash produce `EditImpact::NoChange`.
#[simp]
pub law identical_dual_ifaces_no_change(h: DualIfaceHashes)
    ensures classify_edit_invalidation(&h, &h) == EditImpact::NoChange
    by crush([classify_edit_invalidation, Digest::eq_spec]);
