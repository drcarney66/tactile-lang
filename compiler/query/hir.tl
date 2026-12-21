//! Stable item identity (`ItemId`), diagnostic records (`query::Diag`), stability tiers, and
//! unstable read-only HIR view (`compiler/query/hir.tl`).
//!
//! Foundational module of the `[api]` `compiler/query` crate:
//! - Defines `ItemId(u32)` — stable across body edits that preserve an item's canonical path
//!   (`item_id_stable_across_body_edits`), isolating lint caches, code DB rows, and LSP queries
//!   from volatile `HirItemId` arena indices.
//! - Defines `query::Diag` — the exec diagnostic record returned by `#[lint] fn(q: &Queries[,
//!   item: ItemId]) -> Vec<Diag>`, cleanly distinct from user `effect Diag`.
//! - Defines `StabilityTier` and `ViewVersion`: `HirView` sits in the **unstable** compiler tier
//!   (rebuilt alongside the compiler whenever HIR changes), whereas `Core0View`, `ModelView`,
//!   `AttrView`, and `CallGraphView` sit in the **stable, versioned** tier.
//! - Exposes a strictly read-only `HirView` over the typed, resolved `HirArena` (`compiler/front/hir`);
//!   userland lints, metrics, LSP, and code DB read ONLY these views and never touch raw ASTs.

use compiler::front::hir::{
    BuiltinAttrKind, EffectAtom, EffectClass, HirArena, HirAttrKind, HirBinOp, HirBodyId,
    HirByArg, HirByStep, HirClauseId, HirExprId, HirExprKind, HirHygieneMark, HirItemId,
    HirItemKind, HirModId, HirMode, HirQuantBinder, HirRowId, HirStmtKind, HirTyId, HirType,
    HirUnOp, IntKind, OpenScope, Visibility,
};
use door::types::{DiagSeverity, Diagnostic, Digest, ObLabel, SourceSpan};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::fmt::{Debug, Display, FmtError, Write, dec};
use std::hash::{Hash, Hasher};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::merkle::hash_name;
use term::names::{Name, NameComponent};

pub use compiler::front::hir::{
    AddsMask as QueryAddsMask, BuiltinAttrKind as QueryBuiltinAttrKind,
    ClauseKind as QueryClauseKind, EffectClass as QueryEffectClass, HirMode as QueryHirMode,
    Linearity as QueryLinearity, OpenScope as QueryOpenScope, Visibility as QueryVisibility,
};
pub use door::types::{
    DiagSeverity as QueryDiagSeverity, Digest as QueryDigest, ObKind as QueryObKind,
    ObLabel as QueryObLabel, SourceSpan as QuerySourceSpan,
};

// ---- Constants & Stability-Tier Metadata ------------------------------------------------------------

/// Domain-separation byte for canonical item-path BLAKE3 digests keying `ItemId` stability.
pub const TAG_ITEM_PATH_KEY: u8 = 0x70u8;

/// Unstable compiler ABI version of `HirView` (bumped on any breaking HIR schema revision).
pub const HIR_VIEW_ABI_VERSION: ViewVersion = ViewVersion { major: 0u16, minor: 1u16 };

/// Semantic schema version `(major, minor)` carried by every `compiler/query` read-only view.
pub struct ViewVersion {
    /// Incompatible schema version; consumers require an exact match.
    pub major: u16,
    /// Backwards-compatible additive revision; consumers accept `actual.minor >= required.minor`.
    pub minor: u16,
}

impl ViewVersion {
    /// Constructs a `ViewVersion` from `(major, minor)`.
    pub open(pub) fn new(major: u16, minor: u16) -> (v: ViewVersion)
        ensures v.major == major && v.minor == minor
    {
        ViewVersion { major, minor }
    }

    /// Whether `self` satisfies a consumer compiled against `required` (`major` equal, `minor >= required.minor`).
    pub open(pub) fn is_compatible_with(self, required: ViewVersion) -> (ok: bool)
        ensures ok <==> (self.major == required.major && self.minor >= required.minor)
    {
        self.major == required.major && self.minor >= required.minor
    }
}

impl Copy for ViewVersion {
    open(pub) fn copy(&self) -> (r: ViewVersion)
        ensures r == *self
    {
        ViewVersion { major: self.major, minor: self.minor }
    }
}

impl Clone for ViewVersion {
    open(pub) fn clone(&self) -> (c: ViewVersion)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ViewVersion {
    open(pub) fn eq(&self, other: &ViewVersion) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.major == other.major && self.minor == other.minor
    }
    law eq_spec(a, b) by crush([ViewVersion::eq]);
}

impl Ord for ViewVersion {
    open(pub) fn cmp(&self, other: &ViewVersion) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        match self.major.cmp(&other.major) {
            Ordering::Equal => self.minor.cmp(&other.minor),
            non_eq => non_eq,
        }
    }
    law cmp_eq(a, b) by crush([ViewVersion::cmp]);
    law cmp_antisym(a, b) by crush([ViewVersion::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ViewVersion::cmp]);
}

impl Hash for ViewVersion {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        let s = state.write_u16(self.major);
        s.write_u16(self.minor)
    }
}

/// Stability tier advertised by each `compiler/query` view.
pub enum StabilityTier {
    /// Unstable compiler-internal view (`HirView`): lints reading it are rebuilt with the compiler.
    UnstableCompiler {
        /// Exact compiler-side ABI version required by consumers of this view.
        abi: ViewVersion,
    },
    /// Stable, versioned public view (`Core0View`, `ModelView`, `AttrView`, `CallGraphView`).
    StableVersioned {
        /// Backwards-compatible `(major, minor)` schema version.
        version: ViewVersion,
    },
}

impl StabilityTier {
    /// Whether this view belongs to the stable, versioned tier (`Core0View`, `ModelView`, etc.).
    pub open(pub) fn is_stable(self) -> (stable: bool)
        ensures stable <==> (match self {
            StabilityTier::StableVersioned { .. } => true,
            StabilityTier::UnstableCompiler { .. } => false,
        })
    {
        match self {
            StabilityTier::StableVersioned { .. } => true,
            StabilityTier::UnstableCompiler { .. } => false,
        }
    }

    /// Extracts the underlying `ViewVersion` carried by this tier descriptor.
    pub open(pub) fn version(self) -> (v: ViewVersion)
        ensures match self {
            StabilityTier::UnstableCompiler { abi } => v == abi,
            StabilityTier::StableVersioned { version } => v == version,
        }
    {
        match self {
            StabilityTier::UnstableCompiler { abi } => abi,
            StabilityTier::StableVersioned { version } => version,
        }
    }
}

impl Copy for StabilityTier {
    open(pub) fn copy(&self) -> (r: StabilityTier)
        ensures r == *self
    {
        match self {
            StabilityTier::UnstableCompiler { abi } => StabilityTier::UnstableCompiler { abi: *abi },
            StabilityTier::StableVersioned { version } => StabilityTier::StableVersioned { version: *version },
        }
    }
}

impl Clone for StabilityTier {
    open(pub) fn clone(&self) -> (c: StabilityTier)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for StabilityTier {
    open(pub) fn eq(&self, other: &StabilityTier) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                StabilityTier::UnstableCompiler { abi: a },
                StabilityTier::UnstableCompiler { abi: b },
            ) => a.eq(b),
            (
                StabilityTier::StableVersioned { version: a },
                StabilityTier::StableVersioned { version: b },
            ) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([StabilityTier::eq, ViewVersion::eq_spec]);
}

// ---- Stable `ItemId` & Module Identity --------------------------------------------------------------

/// Stable 32-bit item identifier exposed by `compiler/query`.
///
/// Unlike volatile arena slot indices (`HirItemId`), `ItemId` is anchored to an item's canonical
/// `(crate, module_path, name, disambiguator)` path digest and stays unchanged across body-only
/// edits that preserve the item's path, enabling per-item `#[lint]` memoization and incremental
/// code DB updates.
pub struct ItemId(pub u32);

impl ItemId {
    /// Constructs an `ItemId` from its raw 32-bit value.
    pub open(pub) fn from_raw(raw: u32) -> (id: ItemId)
        ensures id.0 == raw
    {
        ItemId(raw)
    }

    /// Returns the raw 32-bit identifier.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }

    /// Widens the identifier to `usize` for dense table indexing.
    pub open(pub) fn as_usize(self) -> (n: usize)
        ensures n == (self.0 as usize)
    {
        self.0 as usize
    }
}

impl Copy for ItemId {
    open(pub) fn copy(&self) -> (r: ItemId)
        ensures r == *self
    {
        ItemId(self.0)
    }
}

impl Clone for ItemId {
    open(pub) fn clone(&self) -> (c: ItemId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ItemId {
    open(pub) fn eq(&self, other: &ItemId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([ItemId::eq]);
}

impl Ord for ItemId {
    open(pub) fn cmp(&self, other: &ItemId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([ItemId::cmp]);
    law cmp_antisym(a, b) by crush([ItemId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ItemId::cmp]);
}

impl Hash for ItemId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

impl Display for ItemId {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        "item:".view() ++ dec(self.0 as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("item:")?;
        Display::fmt(&self.0, f)
    }
}

impl Debug for ItemId {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "ItemId(".view() ++ dec(self.0 as Nat) ++ ")".view()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("ItemId(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Stable 32-bit module identifier exposed by `compiler/query` (root module is `QueryModId::ROOT`).
pub struct QueryModId(pub u32);

impl QueryModId {
    /// Crate root module handle (`QueryModId(0)`).
    pub const ROOT: QueryModId = QueryModId(0u32);

    /// Constructs a `QueryModId` from its raw 32-bit value.
    pub open(pub) fn from_raw(raw: u32) -> (id: QueryModId)
        ensures id.0 == raw
    {
        QueryModId(raw)
    }

    /// Returns the raw 32-bit module identifier.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }
}

impl Copy for QueryModId {
    open(pub) fn copy(&self) -> (r: QueryModId)
        ensures r == *self
    {
        QueryModId(self.0)
    }
}

impl Clone for QueryModId {
    open(pub) fn clone(&self) -> (c: QueryModId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for QueryModId {
    open(pub) fn eq(&self, other: &QueryModId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([QueryModId::eq]);
}

impl Ord for QueryModId {
    open(pub) fn cmp(&self, other: &QueryModId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([QueryModId::cmp]);
    law cmp_antisym(a, b) by crush([QueryModId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([QueryModId::cmp]);
}

impl Hash for QueryModId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

/// Mapping record linking a stable `ItemId` to its canonical path digest and current `HirItemId`.
pub struct ItemPathBinding {
    /// Path-stable 32-bit item identifier preserved across body edits.
    pub item_id: ItemId,
    /// Volatile arena slot in the current `HirArena.items`.
    pub hir_id: HirItemId,
    /// Canonical structured item path (`crate::mod::item`).
    pub path: Name,
    /// Domain-separated BLAKE3 digest of `(TAG_ITEM_PATH_KEY, path)`.
    pub path_digest: Digest,
}

impl Drop for ItemPathBinding {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ItemPathBinding { item_id: _, hir_id: _, path, path_digest: _ } = self;
        let _ = path;
    }
}

impl Clone for ItemPathBinding {
    effect E = Alloc;

    fn clone(&self) -> (c: ItemPathBinding) with Alloc
        ensures c.item_id == self.item_id
            && c.hir_id == self.hir_id
            && c.path_digest == self.path_digest
    {
        ItemPathBinding {
            item_id: self.item_id,
            hir_id: self.hir_id,
            path: self.path.clone(),
            path_digest: self.path_digest.copy(),
        }
    }
}

// ---- `query::Diag` Diagnostic Record ----------------------------------------------------------------

/// Secondary note line attached to a `query::Diag` (`= note:` / secondary span highlight).
pub struct DiagNote {
    /// Human-readable note message.
    pub message: String,
    /// Optional secondary source span.
    pub span: Option<SourceSpan>,
}

impl Drop for DiagNote {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DiagNote { message, span: _ } = self;
        let _ = message;
    }
}

impl Clone for DiagNote {
    effect E = Alloc;

    fn clone(&self) -> (c: DiagNote) with Alloc
        ensures c.message.view() == self.message.view() && c.span == self.span
    {
        DiagNote {
            message: self.message.clone(),
            span: match self.span {
                Option::Some(sp) => Option::Some(sp.copy()),
                Option::None => Option::None,
            },
        }
    }
}

/// Exec diagnostic record returned by `#[lint] fn(q: &Queries[, item: ItemId]) -> Vec<Diag>`.
///
/// Distinct from the reporting effect `ir::pass::Diag` (`std::effect::Diag` in user code);
/// converted losslessly to `door::types::Diagnostic` (`DoorDiag`) for rustc-layout rendering.
pub struct Diag {
    /// Kebab-case lint or check diagnostic code (for example `"open-body-size"`, `"r1-r6-seq-index"`).
    pub code: String,
    /// Diagnostic severity (`Error`, `Warning`, `Note`, `Help`).
    pub severity: DiagSeverity,
    /// Primary human-readable diagnostic headline.
    pub message: String,
    /// Optional primary source span (`path:line:col`).
    pub span: Option<SourceSpan>,
    /// Optional stable `ItemId` of the diagnosed item (used for per-item `[lints]` budgets).
    pub item: Option<ItemId>,
    /// Optional positional-ordinal-free obligation label (`<scope>.<kind>[(<anchor>)]`).
    pub obligation: Option<ObLabel>,
    /// Additional contextual note lines attached to this diagnostic.
    pub notes: Vec<DiagNote>,
    /// Optional actionable `= help:` suggestion.
    pub help: Option<String>,
}

impl Drop for Diag {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Diag { code, severity: _, message, span: _, item: _, obligation, notes, help } = self;
        let _ = (code, message, obligation, notes, help);
    }
}

impl Clone for Diag {
    effect E = Alloc;

    fn clone(&self) -> (c: Diag) with Alloc
        ensures c.severity == self.severity
            && c.code.view() == self.code.view()
            && c.message.view() == self.message.view()
            && c.span == self.span
            && c.item == self.item
    {
        let mut notes: Vec<DiagNote> = Vec::with_capacity(self.notes.len());
        let mut i: usize = 0usize;
        while i < self.notes.len()
            invariant i <= self.notes.len() && notes.len() == i
            decreases self.notes.len() - i
        {
            notes.push(self.notes[i].clone());
            i += 1usize;
        }
        Diag {
            code: self.code.clone(),
            severity: self.severity.copy(),
            message: self.message.clone(),
            span: match self.span {
                Option::Some(sp) => Option::Some(sp.copy()),
                Option::None => Option::None,
            },
            item: self.item.copy(),
            obligation: match &self.obligation {
                Option::Some(lbl) => Option::Some(lbl.clone()),
                Option::None => Option::None,
            },
            notes,
            help: match &self.help {
                Option::Some(h) => Option::Some(h.clone()),
                Option::None => Option::None,
            },
        }
    }
}

impl Diag {
    /// Constructs a `Warning`-severity `query::Diag` with kebab-case `code` and `message`.
    pub fn warning(code: String, message: String) -> (d: Diag)
        ensures d.severity == DiagSeverity::Warning
            && d.code.view() == code.view()
            && d.message.view() == message.view()
            && d.span.is_none()
            && d.item.is_none()
            && d.obligation.is_none()
            && d.notes.len() == 0usize
            && d.help.is_none()
    {
        Diag {
            code,
            severity: DiagSeverity::Warning,
            message,
            span: Option::None,
            item: Option::None,
            obligation: Option::None,
            notes: Vec::new(),
            help: Option::None,
        }
    }

    /// Constructs an `Error`-severity `query::Diag` with kebab-case `code` and `message`.
    pub fn error(code: String, message: String) -> (d: Diag)
        ensures d.severity == DiagSeverity::Error
            && d.code.view() == code.view()
            && d.message.view() == message.view()
            && d.span.is_none()
            && d.item.is_none()
            && d.obligation.is_none()
            && d.notes.len() == 0usize
            && d.help.is_none()
    {
        Diag {
            code,
            severity: DiagSeverity::Error,
            message,
            span: Option::None,
            item: Option::None,
            obligation: Option::None,
            notes: Vec::new(),
            help: Option::None,
        }
    }

    /// Attaches a primary `SourceSpan` to `self`.
    pub fn with_span(mut self, span: SourceSpan) -> (d: Diag)
        ensures d.span == Option::Some(span)
            && d.severity == self.severity
    {
        self.span = Option::Some(span);
        self
    }

    /// Attaches the diagnosed stable `ItemId` to `self`.
    pub fn with_item(mut self, item: ItemId) -> (d: Diag)
        ensures d.item == Option::Some(item)
            && d.severity == self.severity
    {
        self.item = Option::Some(item);
        self
    }

    /// Attaches an actionable `= help:` string to `self` (drops any previous `help` string via `Alloc`).
    pub fn with_help(mut self, help: String) -> (d: Diag) with Alloc
        ensures d.help.is_some()
            && d.severity == self.severity
    {
        self.help = Option::Some(help);
        self
    }

    /// Appends a contextual `DiagNote` to `self.notes`.
    pub fn push_note(&mut self, note: DiagNote) with Alloc
        ensures self.notes.len() == old(self).notes.len() + 1usize
    {
        self.notes.push(note);
    }

    /// Projects `self` into a `door::types::Diagnostic` (`DoorDiag`) for unified rendering.
    pub fn to_door_diag(&self) -> (d: Diagnostic) with Alloc
        ensures d.severity == self.severity
            && d.code.view() == self.code.view()
            && d.message.view() == self.message.view()
            && d.span == self.span
    {
        Diagnostic {
            code: self.code.clone(),
            severity: self.severity,
            message: self.message.clone(),
            span: match self.span {
                Option::Some(sp) => Option::Some(sp.copy()),
                Option::None => Option::None,
            },
            obligation: match &self.obligation {
                Option::Some(lbl) => Option::Some(lbl.clone()),
                Option::None => Option::None,
            },
            help: match &self.help {
                Option::Some(h) => Option::Some(h.clone()),
                Option::None => Option::None,
            },
        }
    }
}

// ---- Read-Only HIR Item & Module Views (Unstable Tier) ----------------------------------------------

/// Coarse item kind exposed by `HirView` without leaking raw AST nodes.
pub enum HirItemViewKind {
    Mod,
    Struct,
    Enum,
    Effect,
    Trait,
    Impl,
    Fn,
    Law,
    Const,
    TypeAlias,
    EffectAlias,
    ComptimeCall,
}

impl HirItemViewKind {
    /// Canonical lowercase item-kind keyword string.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            HirItemViewKind::Mod => "mod",
            HirItemViewKind::Struct => "struct",
            HirItemViewKind::Enum => "enum",
            HirItemViewKind::Effect => "effect",
            HirItemViewKind::Trait => "trait",
            HirItemViewKind::Impl => "impl",
            HirItemViewKind::Fn => "fn",
            HirItemViewKind::Law => "law",
            HirItemViewKind::Const => "const",
            HirItemViewKind::TypeAlias => "type",
            HirItemViewKind::EffectAlias => "effect_alias",
            HirItemViewKind::ComptimeCall => "comptime",
        }
    }
}

impl Copy for HirItemViewKind {
    open(pub) fn copy(&self) -> (r: HirItemViewKind)
        ensures r == *self
    {
        match self {
            HirItemViewKind::Mod => HirItemViewKind::Mod,
            HirItemViewKind::Struct => HirItemViewKind::Struct,
            HirItemViewKind::Enum => HirItemViewKind::Enum,
            HirItemViewKind::Effect => HirItemViewKind::Effect,
            HirItemViewKind::Trait => HirItemViewKind::Trait,
            HirItemViewKind::Impl => HirItemViewKind::Impl,
            HirItemViewKind::Fn => HirItemViewKind::Fn,
            HirItemViewKind::Law => HirItemViewKind::Law,
            HirItemViewKind::Const => HirItemViewKind::Const,
            HirItemViewKind::TypeAlias => HirItemViewKind::TypeAlias,
            HirItemViewKind::EffectAlias => HirItemViewKind::EffectAlias,
            HirItemViewKind::ComptimeCall => HirItemViewKind::ComptimeCall,
        }
    }
}

impl Clone for HirItemViewKind {
    open(pub) fn clone(&self) -> (c: HirItemViewKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for HirItemViewKind {
    open(pub) fn eq(&self, other: &HirItemViewKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().as_str() == other.copy().as_str()
    }
    law eq_spec(a, b) by crush([HirItemViewKind::eq, HirItemViewKind::as_str]);
}

/// Read-only HIR summary of a `fn` or `ghost fn` item (powering `open_body_size`, `OPEN_FNS`,
/// Ghost-op checks, and `tactic` trapping-arithmetic lints).
pub struct HirFnView {
    /// Evaluation mode (`Exec` vs `Ghost`).
    pub mode: HirMode,
    /// True for low-level `asm fn` declarations.
    pub is_asm: bool,
    /// Body-unfolding transparency scope (`Closed`, `Module`, `Crate`, `Pub`).
    pub open_scope: OpenScope,
    /// True for block-local nested functions (never permitted to carry `open`).
    pub is_local: bool,
    /// Number of declared formal parameters.
    pub param_count: usize,
    /// Number of return tuple parts (exec + ghost).
    pub ret_part_count: usize,
    /// Whether this item carries a body (false for trait decls, `#[prim]`, `#[ffi]` imports, `#[kernel]`).
    pub has_body: bool,
    /// Typed HIR expression node count inside the body (`0` when bodiless; powers `open_body_size`).
    pub body_expr_count: usize,
    /// Number of contract clauses (`requires`, `ok_if`, `ensures`, `exits`, `decreases`).
    pub clause_count: usize,
    /// Whether `div` is present in the function's resolved effect row.
    pub has_div: bool,
    /// Whether `trap` is present in the function's resolved effect row.
    pub has_trap: bool,
    /// Whether `Alloc` is present in the function's resolved effect row.
    pub has_alloc: bool,
    /// Whether `World` is present in the function's resolved effect row.
    pub has_world: bool,
    /// Total count of non-partiality effect atoms in the resolved row.
    pub effect_atom_count: usize,
    /// Owning `impl` item when this function is a method or trait-impl member.
    pub parent_impl: Option<ItemId>,
    /// True if the body contains checked/trapping arithmetic sites (powers `#[tactic]` lint).
    pub has_trapping_arith_in_body: bool,
    /// True if the body indexes or updates `Seq<T>` via linear `s[i]` / `s.set(i, x)` (powers lint).
    pub uses_seq_linear_ops: bool,
    /// True if the body calls `SimWitness::rule` with a target lacking `#[rule]` (powers rule-citation lint).
    pub has_unmarked_rule_citation: bool,
    /// True if the body contains an open `todo` placeholder.
    pub has_todo_hole: bool,
}

impl Copy for HirFnView {
    open(pub) fn copy(&self) -> (r: HirFnView)
        ensures r == *self
    {
        HirFnView {
            mode: self.mode,
            is_asm: self.is_asm,
            open_scope: self.open_scope,
            is_local: self.is_local,
            param_count: self.param_count,
            ret_part_count: self.ret_part_count,
            has_body: self.has_body,
            body_expr_count: self.body_expr_count,
            clause_count: self.clause_count,
            has_div: self.has_div,
            has_trap: self.has_trap,
            has_alloc: self.has_alloc,
            has_world: self.has_world,
            effect_atom_count: self.effect_atom_count,
            parent_impl: self.parent_impl.copy(),
            has_trapping_arith_in_body: self.has_trapping_arith_in_body,
            uses_seq_linear_ops: self.uses_seq_linear_ops,
            has_unmarked_rule_citation: self.has_unmarked_rule_citation,
            has_todo_hole: self.has_todo_hole,
        }
    }
}

impl Clone for HirFnView {
    open(pub) fn clone(&self) -> (c: HirFnView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only HIR summary of a `law` item.
pub struct HirLawView {
    /// Number of universally quantified law parameters.
    pub param_count: usize,
    /// Number of `requires` / `ensures` / `decreases` clauses.
    pub clause_count: usize,
    /// Whether the law has a proof body or `by` clause (false for `#[kernel]` / trait decl laws).
    pub has_body: bool,
    /// True when declared inside a `trait` or `impl Trait`.
    pub is_trait_member: bool,
    /// True when bound to a pinned Lean kernel theorem via `#[kernel("..")]`.
    pub is_kernel_bound: bool,
    /// True when the law declares a non-empty effect row `with R`.
    pub has_effect_row: bool,
    /// Stable `ItemId`s of closed callees explicitly cited via `f::body` in this law's hints.
    pub body_dep_targets: Vec<ItemId>,
}

impl Drop for HirLawView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HirLawView {
            param_count: _,
            clause_count: _,
            has_body: _,
            is_trait_member: _,
            is_kernel_bound: _,
            has_effect_row: _,
            body_dep_targets,
        } = self;
        let _ = body_dep_targets;
    }
}

/// Read-only HIR summary of a `struct` or `ghost struct` item.
pub struct HirStructView {
    /// Total field count.
    pub field_count: usize,
    /// Number of `pub` or `pub(crate)` fields (`0` whenever `invariant_count > 0`).
    pub module_visible_field_count: usize,
    /// Number of declared struct `invariant` clauses.
    pub invariant_count: usize,
    /// True for `ghost struct`.
    pub is_ghost: bool,
    /// True for `linear` / `linear ghost struct`.
    pub is_linear: bool,
}

impl Copy for HirStructView {
    open(pub) fn copy(&self) -> (r: HirStructView)
        ensures r == *self
    {
        HirStructView {
            field_count: self.field_count,
            module_visible_field_count: self.module_visible_field_count,
            invariant_count: self.invariant_count,
            is_ghost: self.is_ghost,
            is_linear: self.is_linear,
        }
    }
}

impl Clone for HirStructView {
    open(pub) fn clone(&self) -> (c: HirStructView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only HIR summary of an `enum` or `ghost enum` item.
pub struct HirEnumView {
    /// Total variant count.
    pub variant_count: usize,
    /// True for `ghost enum`.
    pub is_ghost: bool,
    /// True for `linear` / `linear ghost enum`.
    pub is_linear: bool,
}

impl Copy for HirEnumView {
    open(pub) fn copy(&self) -> (r: HirEnumView)
        ensures r == *self
    {
        HirEnumView {
            variant_count: self.variant_count,
            is_ghost: self.is_ghost,
            is_linear: self.is_linear,
        }
    }
}

impl Clone for HirEnumView {
    open(pub) fn clone(&self) -> (c: HirEnumView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only HIR summary of an `effect` item.
pub struct HirEffectView {
    /// Total declared effect operations.
    pub op_count: usize,
    /// Count of `ctl fn` control operations.
    pub control_op_count: usize,
    /// Count of tail-resumptive `fn` operations.
    pub tail_resumptive_op_count: usize,
    /// Count of associated `ghost fn` helpers inside `effect E { .. }`.
    pub ghost_helper_count: usize,
}

impl Copy for HirEffectView {
    open(pub) fn copy(&self) -> (r: HirEffectView)
        ensures r == *self
    {
        HirEffectView {
            op_count: self.op_count,
            control_op_count: self.control_op_count,
            tail_resumptive_op_count: self.tail_resumptive_op_count,
            ghost_helper_count: self.ghost_helper_count,
        }
    }
}

impl Clone for HirEffectView {
    open(pub) fn clone(&self) -> (c: HirEffectView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only HIR summary of a `trait` or `ghost trait` item.
pub struct HirTraitView {
    /// True for `ghost trait`.
    pub is_ghost: bool,
    /// Total trait member items (`fn`, `ghost fn`, `law`, `type`, `const`).
    pub member_count: usize,
    /// Count of associated `effect E;` declarations.
    pub assoc_effect_count: usize,
    /// Count of `law` members inside the trait.
    pub law_count: usize,
}

impl Copy for HirTraitView {
    open(pub) fn copy(&self) -> (r: HirTraitView)
        ensures r == *self
    {
        HirTraitView {
            is_ghost: self.is_ghost,
            member_count: self.member_count,
            assoc_effect_count: self.assoc_effect_count,
            law_count: self.law_count,
        }
    }
}

impl Clone for HirTraitView {
    open(pub) fn clone(&self) -> (c: HirTraitView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only HIR summary of an `impl` block (inherent, trait, or effect inherent `impl`).
pub struct HirImplView {
    /// Implemented trait's stable `ItemId` (`Option::None` for inherent `impl` blocks).
    pub trait_item: Option<ItemId>,
    /// True for inherent `impl<..> E<..>` of ghost helpers on an `effect E`.
    pub is_effect_impl: bool,
    /// True for `impl Drop for ..`.
    pub is_drop_impl: bool,
    /// Number of member items in this `impl` block.
    pub member_count: usize,
}

impl Copy for HirImplView {
    open(pub) fn copy(&self) -> (r: HirImplView)
        ensures r == *self
    {
        HirImplView {
            trait_item: self.trait_item.copy(),
            is_effect_impl: self.is_effect_impl,
            is_drop_impl: self.is_drop_impl,
            member_count: self.member_count,
        }
    }
}

impl Clone for HirImplView {
    open(pub) fn clone(&self) -> (c: HirImplView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Read-only HIR view of one resolved module in the crate's `mod` tree.
pub struct HirModView {
    /// Stable query module handle.
    pub mod_id: QueryModId,
    /// Underlying front-end HIR module index.
    pub hir_mod_id: HirModId,
    /// Parent module (`Option::None` for crate root `QueryModId::ROOT`).
    pub parent: Option<QueryModId>,
    /// Canonical structured module path.
    pub path: Name,
    /// Module visibility (`Private`, `Crate`, `Pub`).
    pub vis: Visibility,
    /// Direct child items belonging to this module, in deterministic declaration order.
    pub items: Vec<ItemId>,
    /// Modules opted into via `#![auto(..)]` on this module.
    pub auto_rule_mods: Vec<QueryModId>,
    /// Source span of the module declaration.
    pub span: SourceSpan,
}

impl Drop for HirModView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HirModView {
            mod_id: _,
            hir_mod_id: _,
            parent: _,
            path,
            vis: _,
            items,
            auto_rule_mods,
            span: _,
        } = self;
        let _ = (path, items, auto_rule_mods);
    }
}

/// Read-only HIR view of one resolved top-level or associated item.
pub struct HirItemView {
    /// Path-stable 32-bit item handle (`ItemId`).
    pub id: ItemId,
    /// Current arena slot in `HirArena.items`.
    pub hir_id: HirItemId,
    /// Enclosing module handle.
    pub parent_mod: QueryModId,
    /// Canonical structured path (`crate::mod::name`).
    pub path: Name,
    /// Canonical BLAKE3 digest of `(TAG_ITEM_PATH_KEY, path)`.
    pub path_digest: Digest,
    /// Visibility (`Private`, `Crate`, `Pub`).
    pub vis: Visibility,
    /// Coarse item kind.
    pub kind: HirItemViewKind,
    /// Mode (`Exec` vs `Ghost`).
    pub mode: HirMode,
    /// Body-unfolding scope (`Closed` for non-functions and closed exec fns).
    pub open_scope: OpenScope,
    /// Number of declared generic parameters (`T`, `const N`, `effect E`).
    pub generic_count: usize,
    /// True when produced by item-comptime expansion (`#[derive]`, `#[attribute(.., adds(..))]`, `comptime`).
    pub is_expanded: bool,
    /// True when this local declaration shadows a prelude name.
    pub shadows_prelude: bool,
    /// Source span of the item declaration.
    pub span: SourceSpan,
    /// Function-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Fn`).
    pub fn_view: Option<HirFnView>,
    /// Law-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Law`).
    pub law_view: Option<HirLawView>,
    /// Struct-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Struct`).
    pub struct_view: Option<HirStructView>,
    /// Enum-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Enum`).
    pub enum_view: Option<HirEnumView>,
    /// Effect-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Effect`).
    pub effect_view: Option<HirEffectView>,
    /// Trait-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Trait`).
    pub trait_view: Option<HirTraitView>,
    /// Impl-specific read-only summary (`Option::Some` iff `kind == HirItemViewKind::Impl`).
    pub impl_view: Option<HirImplView>,
}

impl Drop for HirItemView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HirItemView {
            id: _,
            hir_id: _,
            parent_mod: _,
            path,
            path_digest: _,
            vis: _,
            kind: _,
            mode: _,
            open_scope: _,
            generic_count: _,
            is_expanded: _,
            shadows_prelude: _,
            span: _,
            fn_view: _,
            law_view,
            struct_view: _,
            enum_view: _,
            effect_view: _,
            trait_view: _,
            impl_view: _,
        } = self;
        let _ = (path, law_view);
    }
}

impl HirItemView {
    /// Whether this item is an `open`, `open(crate)`, or `open(pub)` exec function (for `OPEN_FNS` ratchet).
    pub open(pub) fn is_open_exec_fn(&self) -> (open_exec: bool)
        ensures open_exec <==> (self.kind == HirItemViewKind::Fn
            && self.mode == HirMode::Exec
            && self.open_scope != OpenScope::Closed)
    {
        self.kind == HirItemViewKind::Fn
            && self.mode == HirMode::Exec
            && self.open_scope != OpenScope::Closed
    }
}

// ---- `HirView` (Unstable Read-Only Facade Over `HirArena`) ------------------------------------------

/// Ghost predicate: `after` preserves every `ItemId` from `before` whose canonical `path_digest`
/// still exists (: `ItemId` is stable across body edits preserving path).
pub open(pub) ghost fn item_id_stable_across_body_edits(
    before: Seq<ItemPathBinding>,
    after: Seq<ItemPathBinding>,
) -> Prop {
    forall i: Nat, j: Nat {
        (i < before.len()
            && j < after.len()
            && before.index_at(i).path_digest == after.index_at(j).path_digest)
            ==> (before.index_at(i).item_id == after.index_at(j).item_id)
    }
}

/// Ghost predicate: all `ItemId`s stored in `items` are pairwise distinct.
pub open(pub) ghost fn hir_item_views_unique_ids(items: Seq<HirItemView>) -> Prop {
    forall i: Nat, j: Nat {
        (i < items.len() && j < items.len() && items.index_at(i).id == items.index_at(j).id)
            ==> (i == j)
    }
}

/// Unstable read-only view over a crate's typed, resolved HIR.
///
/// Storage fields are private so userland `#[lint]` and `#[metric]` crates can only inspect
/// resolved HIR data through read-only accessors and can never mutate HIR or reach the raw AST.
pub struct HirView {
    abi_version: ViewVersion,
    crate_name: String,
    crate_source_hash: Digest,
    items: Vec<HirItemView>,
    mods: Vec<HirModView>,
    bindings: Vec<ItemPathBinding>,
    main_item: Option<ItemId>,
}

impl Drop for HirView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HirView {
            abi_version: _,
            crate_name,
            crate_source_hash: _,
            items,
            mods,
            bindings,
            main_item: _,
        } = self;
        let _ = (crate_name, items, mods, bindings);
    }
}

impl HirView {
    /// Stability tier of `HirView` (always `StabilityTier::UnstableCompiler`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures !tier.is_stable() && tier.version() == self.abi_version()
    {
        StabilityTier::UnstableCompiler { abi: self.abi_version }
    }

    /// Unstable compiler ABI version of this `HirView`.
    pub fn abi_version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.abi_version
    }

    /// Name of the crate described by this view.
    pub fn crate_name(&self) -> (name: &str)
        ensures true
    {
        self.crate_name.as_str()
    }

    /// Content-addressed BLAKE3 source digest of the crate (including comptime expansion output).
    pub fn crate_source_hash(&self) -> (h: Digest)
        ensures true
    {
        self.crate_source_hash.copy()
    }

    /// Total number of resolved items in this view.
    pub fn item_count(&self) -> (n: usize)
        ensures (n as Nat) == self.all_items().view().len()
    {
        self.items.len()
    }

    /// Total number of resolved modules in this view.
    pub fn mod_count(&self) -> (n: usize)
        ensures (n as Nat) == self.all_modules().view().len()
    {
        self.mods.len()
    }

    /// Read-only slice of all resolved `HirItemView`s in deterministic crate order.
    pub fn all_items(&self) -> (xs: &[HirItemView])
        ensures true
    {
        self.items.as_slice()
    }

    /// Read-only slice of all resolved `HirModView`s in deterministic module order.
    pub fn all_modules(&self) -> (ms: &[HirModView])
        ensures true
    {
        self.mods.as_slice()
    }

    /// Read-only slice of stable `ItemId <-> (path_digest, HirItemId)` bindings for incremental reuse.
    pub fn path_bindings(&self) -> (bs: &[ItemPathBinding])
        ensures true
    {
        self.bindings.as_slice()
    }

    /// Looks up the read-only `HirItemView` for stable identifier `id`.
    pub fn item(&self, id: ItemId) -> (it: Option<&HirItemView>)
        ensures match it {
            Option::Some(v) => v.id == id,
            Option::None => true,
        }
    {
        let idx = id.as_usize();
        if idx < self.items.len() && self.items[idx].id == id {
            return Option::Some(&self.items[idx]);
        }
        let mut i: usize = 0usize;
        while i < self.items.len()
            invariant i <= self.items.len()
            decreases self.items.len() - i
        {
            if self.items[i].id == id {
                return Option::Some(&self.items[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Resolves a canonical `(TAG_ITEM_PATH_KEY, path)` BLAKE3 digest to its stable `ItemId`.
    pub fn item_by_path_digest(&self, path_digest: Digest) -> (id: Option<ItemId>)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.bindings.len()
            invariant i <= self.bindings.len()
            decreases self.bindings.len() - i
        {
            if self.bindings[i].path_digest == path_digest {
                return Option::Some(self.bindings[i].item_id);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Maps a volatile front-end `HirItemId` to its stable query `ItemId`.
    pub fn item_by_hir_id(&self, hir_id: HirItemId) -> (id: Option<ItemId>)
        ensures true
    {
        let idx = hir_id.as_usize();
        if idx < self.bindings.len() && self.bindings[idx].hir_id == hir_id {
            return Option::Some(self.bindings[idx].item_id);
        }
        let mut i: usize = 0usize;
        while i < self.bindings.len()
            invariant i <= self.bindings.len()
            decreases self.bindings.len() - i
        {
            if self.bindings[i].hir_id == hir_id {
                return Option::Some(self.bindings[i].item_id);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Maps a stable query `ItemId` back to its current `HirItemId` inside the active `HirArena`.
    pub fn hir_id_of(&self, id: ItemId) -> (hid: Option<HirItemId>)
        ensures true
    {
        let idx = id.as_usize();
        if idx < self.bindings.len() && self.bindings[idx].item_id == id {
            return Option::Some(self.bindings[idx].hir_id);
        }
        let mut i: usize = 0usize;
        while i < self.bindings.len()
            invariant i <= self.bindings.len()
            decreases self.bindings.len() - i
        {
            if self.bindings[i].item_id == id {
                return Option::Some(self.bindings[i].hir_id);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Looks up the read-only `HirModView` for module handle `mod_id`.
    pub fn module(&self, mod_id: QueryModId) -> (m: Option<&HirModView>)
        ensures match m {
            Option::Some(mv) => mv.mod_id == mod_id,
            Option::None => true,
        }
    {
        let idx = mod_id.index() as usize;
        if idx < self.mods.len() && self.mods[idx].mod_id == mod_id {
            return Option::Some(&self.mods[idx]);
        }
        let mut i: usize = 0usize;
        while i < self.mods.len()
            invariant i <= self.mods.len()
            decreases self.mods.len() - i
        {
            if self.mods[i].mod_id == mod_id {
                return Option::Some(&self.mods[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Resolved crate-root `fn main` item, if this crate is a binary target.
    pub fn main_item(&self) -> (m: Option<ItemId>)
        ensures true
    {
        self.main_item.copy()
    }

    /// Counts all `open` / `open(crate)` / `open(pub)` exec functions in this crate (`OPEN_FNS` metric).
    pub fn open_exec_fn_count(&self) -> (n: usize)
        ensures n <= self.item_count()
    {
        let mut count: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.items.len()
            invariant i <= self.items.len() && count <= i
            decreases self.items.len() - i
        {
            if self.items[i].is_open_exec_fn() {
                count += 1usize;
            }
            i += 1usize;
        }
        count
    }

    /// Collects all local declarations that shadow a prelude item (the syntax rules lint helper).
    pub fn prelude_shadow_items(&self) -> (ids: Vec<ItemId>) with Alloc
        ensures ids.len() <= self.item_count()
    {
        let mut out: Vec<ItemId> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.items.len()
            invariant i <= self.items.len() && out.len() <= i
            decreases self.items.len() - i
        {
            if self.items[i].shadows_prelude {
                out.push(self.items[i].id);
            }
            i += 1usize;
        }
        out
    }

    /// Builds a read-only `HirView` from `arena`, preserving every `ItemId` from `prev_bindings`
    /// whose canonical item path digest survives (`item_id_stable_across_body_edits`).
    pub fn from_hir_arena(
        arena: &HirArena,
        prev_bindings: &[ItemPathBinding],
    ) -> (view: HirView) with Alloc + Steps
        ensures !view.stability_tier().is_stable()
        ensures view.item_count() == arena.item_count()
        ensures hir_item_views_unique_ids(view.all_items().view())
        ensures item_id_stable_across_body_edits(
            prev_bindings.view(),
            view.path_bindings().view(),
        )
    {
        let n_items = arena.items.len();
        let mut prev_by_digest: HashMap<Digest, ItemId> = HashMap::with_capacity(prev_bindings.len());
        let mut used_ids: HashMap<ItemId, bool> = HashMap::with_capacity(prev_bindings.len() + n_items);
        let mut next_fresh_raw: u32 = 0u32;

        let mut pi: usize = 0usize;
        while pi < prev_bindings.len()
            invariant pi <= prev_bindings.len()
            decreases prev_bindings.len() - pi
        {
            Steps::tick(1u64);
            let pb = &prev_bindings[pi];
            prev_by_digest.insert(pb.path_digest.copy(), pb.item_id);
            let raw = pb.item_id.index();
            if raw >= next_fresh_raw && raw < u32::MAX {
                next_fresh_raw = raw + 1u32;
            }
            pi += 1usize;
        }

        // Index lang/kernel items strictly by built-in attributes (zero library-name spelling magic).
        let world_item = find_builtin_key_item(arena, BuiltinAttrKind::Lang, "world");
        let alloc_item = find_builtin_key_item(arena, BuiltinAttrKind::Lang, "alloc");
        let seq_item = find_builtin_key_item(arena, BuiltinAttrKind::Lang, "seq");
        let list_get_item = find_builtin_key_item(arena, BuiltinAttrKind::Kernel, "List.get");
        let list_set_item = find_builtin_key_item(arena, BuiltinAttrKind::Kernel, "List.set");
        let sim_rule_item = find_builtin_key_item(arena, BuiltinAttrKind::Prim, "sim_witness.rule");

        let mut lang_leaf_digests: HashMap<Digest, bool> = HashMap::new();
        let mut li: usize = 0usize;
        while li < n_items
            invariant li <= n_items
            decreases n_items - li
        {
            if hir_item_has_builtin(arena, arena.items[li].id, BuiltinAttrKind::Lang) {
                let leaf_d = hash_name(&arena.items[li].name);
                lang_leaf_digests.insert(leaf_d, true);
            }
            li += 1usize;
        }

        // Pass 1: build canonical paths, disambiguate duplicates, and assign stable ItemIds.
        let mut paths: Vec<Name> = Vec::with_capacity(n_items);
        let mut path_digests: Vec<Digest> = Vec::with_capacity(n_items);
        let mut hir_to_item: Vec<ItemId> = Vec::with_capacity(n_items);
        let mut bindings: Vec<ItemPathBinding> = Vec::with_capacity(n_items);
        let mut base_path_counts: HashMap<Digest, u32> = HashMap::with_capacity(n_items);

        let mut i: usize = 0usize;
        while i < n_items
            invariant i <= n_items
            invariant paths.len() == i
            invariant path_digests.len() == i
            invariant hir_to_item.len() == i
            invariant bindings.len() == i
            decreases n_items - i
        {
            Steps::tick(1u64);
            let hir_it = &arena.items[i];
            let mut full_path = build_canonical_item_path(arena, hir_it.id);
            let base_digest = compute_item_path_digest(&full_path);
            let occ = match base_path_counts.get(&base_digest) {
                Option::Some(cnt) => *cnt,
                Option::None => 0u32,
            };
            if occ < u32::MAX {
                base_path_counts.insert(base_digest.copy(), occ + 1u32);
            }
            if occ > 0u32 {
                full_path.push_num(occ as u64);
            }
            let path_digest = if occ == 0u32 {
                base_digest
            } else {
                compute_item_path_digest(&full_path)
            };

            let assigned_id = match prev_by_digest.get(&path_digest) {
                Option::Some(prev_id) => {
                    if !used_ids.contains_key(prev_id) {
                        *prev_id
                    } else {
                        alloc_fresh_item_id(&mut next_fresh_raw, &used_ids)
                    }
                }
                Option::None => alloc_fresh_item_id(&mut next_fresh_raw, &used_ids),
            };
            used_ids.insert(assigned_id, true);

            bindings.push(ItemPathBinding {
                item_id: assigned_id,
                hir_id: hir_it.id,
                path: full_path.clone(),
                path_digest: path_digest.copy(),
            });
            paths.push(full_path);
            path_digests.push(path_digest);
            hir_to_item.push(assigned_id);
            i += 1usize;
        }

        // Reusable generation stamps for O(total_exprs) body scanning across all functions.
        let mut expr_stamp: Vec<u32> = Vec::filled(arena.exprs.len(), 0u32);
        let mut cur_stamp: u32 = 0u32;

        // Pass 2: materialize read-only HirItemViews.
        let mut items: Vec<HirItemView> = Vec::with_capacity(n_items);
        let mut k: usize = 0usize;
        while k < n_items
            invariant k <= n_items && items.len() == k
            decreases n_items - k
        {
            Steps::tick(1u64);
            let hir_it = &arena.items[k];
            let id = hir_to_item[k];
            let parent_mod = QueryModId::from_raw(hir_it.parent_mod.index());
            let is_expanded = hir_it.origin_hygiene != HirHygieneMark::ROOT;
            let leaf_d = hash_name(&hir_it.name);
            let shadows_prelude = !hir_item_has_builtin(arena, hir_it.id, BuiltinAttrKind::Lang)
                && lang_leaf_digests.contains_key(&leaf_d);

            let (
                kind,
                mode,
                open_scope,
                fn_view,
                law_view,
                struct_view,
                enum_view,
                effect_view,
                trait_view,
                impl_view,
            ): (
                HirItemViewKind,
                HirMode,
                OpenScope,
                Option<HirFnView>,
                Option<HirLawView>,
                Option<HirStructView>,
                Option<HirEnumView>,
                Option<HirEffectView>,
                Option<HirTraitView>,
                Option<HirImplView>,
            ) = match &hir_it.kind {
                HirItemKind::Mod { .. } => (
                    HirItemViewKind::Mod,
                    HirMode::Exec,
                    OpenScope::Closed,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                ),
                HirItemKind::Struct { fields, invariants, is_ghost, is_linear, .. } => {
                    let mut vis_fields: usize = 0usize;
                    let mut fi: usize = 0usize;
                    while fi < fields.len()
                        invariant fi <= fields.len() && vis_fields <= fi
                        decreases fields.len() - fi
                    {
                        let fid = fields[fi];
                        if (fid.index() as usize) < arena.fields.len()
                            && arena.field(fid).vis.is_module_visible()
                        {
                            vis_fields += 1usize;
                        }
                        fi += 1usize;
                    }
                    let sv = HirStructView {
                        field_count: fields.len(),
                        module_visible_field_count: vis_fields,
                        invariant_count: invariants.len(),
                        is_ghost: *is_ghost,
                        is_linear: *is_linear,
                    };
                    let m = if *is_ghost { HirMode::Ghost } else { HirMode::Exec };
                    (
                        HirItemViewKind::Struct,
                        m,
                        OpenScope::Closed,
                        Option::None,
                        Option::None,
                        Option::Some(sv),
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                    )
                }
                HirItemKind::Enum { variants, is_ghost, is_linear } => {
                    let ev = HirEnumView {
                        variant_count: variants.len(),
                        is_ghost: *is_ghost,
                        is_linear: *is_linear,
                    };
                    let m = if *is_ghost { HirMode::Ghost } else { HirMode::Exec };
                    (
                        HirItemViewKind::Enum,
                        m,
                        OpenScope::Closed,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::Some(ev),
                        Option::None,
                        Option::None,
                        Option::None,
                    )
                }
                HirItemKind::Effect { ops, ghost_helpers } => {
                    let mut ctl_cnt: usize = 0usize;
                    let mut tr_cnt: usize = 0usize;
                    let mut oi: usize = 0usize;
                    while oi < ops.len()
                        invariant oi <= ops.len() && ctl_cnt <= oi && tr_cnt <= oi
                        decreases ops.len() - oi
                    {
                        match ops[oi].class {
                            EffectClass::Control => ctl_cnt += 1usize,
                            EffectClass::TailResumptive => tr_cnt += 1usize,
                        }
                        oi += 1usize;
                    }
                    let efv = HirEffectView {
                        op_count: ops.len(),
                        control_op_count: ctl_cnt,
                        tail_resumptive_op_count: tr_cnt,
                        ghost_helper_count: ghost_helpers.len(),
                    };
                    (
                        HirItemViewKind::Effect,
                        HirMode::Exec,
                        OpenScope::Closed,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::Some(efv),
                        Option::None,
                        Option::None,
                    )
                }
                HirItemKind::Trait { is_ghost, members, assoc_effects } => {
                    let mut law_cnt: usize = 0usize;
                    let mut mi: usize = 0usize;
                    while mi < members.len()
                        invariant mi <= members.len() && law_cnt <= mi
                        decreases members.len() - mi
                    {
                        if let Option::Some(mem) = arena.get_item(members[mi]) {
                            if let HirItemKind::Law { .. } = &mem.kind {
                                law_cnt += 1usize;
                            }
                        }
                        mi += 1usize;
                    }
                    let tv = HirTraitView {
                        is_ghost: *is_ghost,
                        member_count: members.len(),
                        assoc_effect_count: assoc_effects.len(),
                        law_count: law_cnt,
                    };
                    let m = if *is_ghost { HirMode::Ghost } else { HirMode::Exec };
                    (
                        HirItemViewKind::Trait,
                        m,
                        OpenScope::Closed,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::Some(tv),
                        Option::None,
                    )
                }
                HirItemKind::Impl { trait_item, is_effect_impl, is_drop_impl, members, .. } => {
                    let mapped_trait = match *trait_item {
                        Option::Some(tid) => map_hir_id_slice(hir_to_item.as_slice(), tid),
                        Option::None => Option::None,
                    };
                    let iv = HirImplView {
                        trait_item: mapped_trait,
                        is_effect_impl: *is_effect_impl,
                        is_drop_impl: *is_drop_impl,
                        member_count: members.len(),
                    };
                    (
                        HirItemViewKind::Impl,
                        HirMode::Exec,
                        OpenScope::Closed,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::Some(iv),
                    )
                }
                HirItemKind::Fn {
                    mode,
                    is_asm,
                    open_scope,
                    is_local,
                    params,
                    ret_parts,
                    row,
                    clauses,
                    body,
                    parent_impl,
                    ..
                } => {
                    let (has_div, has_trap, has_alloc, has_world, effect_atom_count) =
                        inspect_hir_row(arena, *row, alloc_item, world_item);
                    let mapped_parent_impl = match *parent_impl {
                        Option::Some(pid) => map_hir_id_slice(hir_to_item.as_slice(), pid),
                        Option::None => Option::None,
                    };
                    let (
                        body_expr_count,
                        has_trapping_arith_in_body,
                        uses_seq_linear_ops,
                        has_unmarked_rule_citation,
                        has_todo_hole,
                    ) = match *body {
                        Option::Some(bid) => scan_fn_body_metrics(
                            arena,
                            bid,
                            seq_item,
                            list_get_item,
                            list_set_item,
                            sim_rule_item,
                            &mut expr_stamp,
                            &mut cur_stamp,
                        ),
                        Option::None => (0usize, false, false, false, false),
                    };
                    let fv = HirFnView {
                        mode: *mode,
                        is_asm: *is_asm,
                        open_scope: *open_scope,
                        is_local: *is_local,
                        param_count: params.len(),
                        ret_part_count: ret_parts.len(),
                        has_body: body.is_some(),
                        body_expr_count,
                        clause_count: clauses.len(),
                        has_div,
                        has_trap,
                        has_alloc,
                        has_world,
                        effect_atom_count,
                        parent_impl: mapped_parent_impl,
                        has_trapping_arith_in_body,
                        uses_seq_linear_ops,
                        has_unmarked_rule_citation,
                        has_todo_hole,
                    };
                    (
                        HirItemViewKind::Fn,
                        *mode,
                        *open_scope,
                        Option::Some(fv),
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                    )
                }
                HirItemKind::Law {
                    params,
                    row,
                    clauses,
                    body,
                    is_trait_member,
                    is_kernel_bound,
                    body_dep_targets,
                } => {
                    let has_effect_row = match arena.get_row(*row) {
                        Option::Some(r) => r.atoms.len() > 0usize,
                        Option::None => false,
                    };
                    let mut mapped_deps: Vec<ItemId> = Vec::with_capacity(body_dep_targets.len());
                    let mut di: usize = 0usize;
                    while di < body_dep_targets.len()
                        invariant di <= body_dep_targets.len()
                        decreases body_dep_targets.len() - di
                    {
                        if let Option::Some(tid) =
                            map_hir_id_slice(hir_to_item.as_slice(), body_dep_targets[di])
                        {
                            mapped_deps.push(tid);
                        }
                        di += 1usize;
                    }
                    let lv = HirLawView {
                        param_count: params.len(),
                        clause_count: clauses.len(),
                        has_body: body.is_some(),
                        is_trait_member: *is_trait_member,
                        is_kernel_bound: *is_kernel_bound,
                        has_effect_row,
                        body_dep_targets: mapped_deps,
                    };
                    (
                        HirItemViewKind::Law,
                        HirMode::Ghost,
                        OpenScope::Closed,
                        Option::None,
                        Option::Some(lv),
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                        Option::None,
                    )
                }
                HirItemKind::Const { mode, .. } => (
                    HirItemViewKind::Const,
                    *mode,
                    OpenScope::Closed,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                ),
                HirItemKind::TypeAlias { mode, .. } => (
                    HirItemViewKind::TypeAlias,
                    *mode,
                    OpenScope::Closed,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                ),
                HirItemKind::EffectAlias { .. } => (
                    HirItemViewKind::EffectAlias,
                    HirMode::Exec,
                    OpenScope::Closed,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                ),
                HirItemKind::ComptimeCall { .. } => (
                    HirItemViewKind::ComptimeCall,
                    HirMode::Exec,
                    OpenScope::Closed,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                    Option::None,
                ),
            };

            items.push(HirItemView {
                id,
                hir_id: hir_it.id,
                parent_mod,
                path: paths[k].clone(),
                path_digest: path_digests[k].copy(),
                vis: hir_it.vis,
                kind,
                mode,
                open_scope,
                generic_count: hir_it.generics.len(),
                is_expanded,
                shadows_prelude,
                span: hir_it.span.copy(),
                fn_view,
                law_view,
                struct_view,
                enum_view,
                effect_view,
                trait_view,
                impl_view,
            });
            k += 1usize;
        }

        // Pass 3: materialize read-only HirModViews.
        let n_mods = arena.mods.len();
        let mut mods: Vec<HirModView> = Vec::with_capacity(n_mods);
        let mut mi: usize = 0usize;
        while mi < n_mods
            invariant mi <= n_mods && mods.len() == mi
            decreases n_mods - mi
        {
            Steps::tick(1u64);
            let hm = &arena.mods[mi];
            let mod_id = QueryModId::from_raw(hm.id.index());
            let parent = match hm.parent {
                Option::Some(pm) => Option::Some(QueryModId::from_raw(pm.index())),
                Option::None => Option::None,
            };
            let mod_path = build_canonical_mod_path(arena, hm.id);
            let mut mod_items: Vec<ItemId> = Vec::with_capacity(hm.items.len());
            let mut ii: usize = 0usize;
            while ii < hm.items.len()
                invariant ii <= hm.items.len()
                decreases hm.items.len() - ii
            {
                if let Option::Some(mapped) = map_hir_id_slice(hir_to_item.as_slice(), hm.items[ii])
                {
                    mod_items.push(mapped);
                }
                ii += 1usize;
            }
            let mut auto_mods: Vec<QueryModId> = Vec::with_capacity(hm.auto_rule_mods.len());
            let mut ai: usize = 0usize;
            while ai < hm.auto_rule_mods.len()
                invariant ai <= hm.auto_rule_mods.len()
                decreases hm.auto_rule_mods.len() - ai
            {
                auto_mods.push(QueryModId::from_raw(hm.auto_rule_mods[ai].index()));
                ai += 1usize;
            }
            mods.push(HirModView {
                mod_id,
                hir_mod_id: hm.id,
                parent,
                path: mod_path,
                vis: hm.vis,
                items: mod_items,
                auto_rule_mods: auto_mods,
                span: hm.span.copy(),
            });
            mi += 1usize;
        }

        let main_item = match arena.main_item {
            Option::Some(mid) => map_hir_id_slice(hir_to_item.as_slice(), mid),
            Option::None => Option::None,
        };

        HirView {
            abi_version: HIR_VIEW_ABI_VERSION,
            crate_name: arena.crate_name.clone(),
            crate_source_hash: arena.crate_source_hash.copy(),
            items,
            mods,
            bindings,
            main_item,
        }
    }
}

// ---- Private Helpers for `HirView::from_hir_arena` --------------------------------------------------

/// Computes domain-separated BLAKE3 digest of `(TAG_ITEM_PATH_KEY, path)`.
fn compute_item_path_digest(path: &Name) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_ITEM_PATH_KEY];
    h.update(tag.as_slice());
    let name_d = hash_name(path);
    h.update(name_d.as_bytes().as_slice());
    h.finalize()
}

/// Appends every component of `src` onto `dst`.
fn append_name_parts(dst: &mut Name, src: &Name) with Alloc {
    let cs = src.components();
    let mut i: usize = 0usize;
    while i < cs.len()
        invariant i <= cs.len()
        decreases cs.len() - i
    {
        match &cs[i] {
            NameComponent::Str(s) => dst.push_str(s.as_str()),
            NameComponent::Num(n) => dst.push_num(*n),
        }
        i += 1usize;
    }
}

/// Builds the canonical structured path `crate::mod::..::item` for `item_id`.
fn build_canonical_item_path(arena: &HirArena, item_id: HirItemId) -> (p: Name) with Alloc
    requires (item_id.index() as usize) < arena.items.len()
    ensures true
{
    let mut out = Name::anonymous();
    if !arena.crate_name.is_empty() {
        out.push_str(arena.crate_name.as_str());
    }
    let scope = arena.item_scope_names(item_id);
    let mut i: usize = 0usize;
    while i < scope.len()
        invariant i <= scope.len()
        decreases scope.len() - i
    {
        append_name_parts(&mut out, &scope[i]);
        i += 1usize;
    }
    out
}

/// Builds the canonical structured path `crate::mod::..` for module `mod_id`.
fn build_canonical_mod_path(arena: &HirArena, mod_id: HirModId) -> (p: Name) with Alloc {
    let mut rev_mods: Vec<usize> = Vec::new();
    let mut cur = mod_id;
    let mut steps: usize = 0usize;
    while steps < arena.mods.len()
        invariant steps <= arena.mods.len()
        decreases arena.mods.len() - steps
    {
        let idx = cur.index() as usize;
        if idx >= arena.mods.len() {
            break;
        }
        let m = &arena.mods[idx];
        if !m.name.is_anonymous() {
            rev_mods.push(idx);
        }
        match m.parent {
            Option::Some(pm) => {
                if pm == cur {
                    break;
                }
                cur = pm;
            }
            Option::None => break,
        }
        steps += 1usize;
    }
    let mut out = Name::anonymous();
    if !arena.crate_name.is_empty() {
        out.push_str(arena.crate_name.as_str());
    }
    let mut k = rev_mods.len();
    while k > 0usize
        decreases k
    {
        k -= 1usize;
        append_name_parts(&mut out, &arena.mods[rev_mods[k]].name);
    }
    out
}

/// Allocates the next unused `ItemId` strictly avoiding collisions in `used_ids`.
fn alloc_fresh_item_id(next_raw: &mut u32, used_ids: &HashMap<ItemId, bool>) -> (id: ItemId) {
    let mut cur = *next_raw;
    let mut tries: usize = 0usize;
    let limit = used_ids.len() + 1usize;
    while tries < limit
        invariant tries <= limit
        decreases limit - tries
    {
        let cand = ItemId::from_raw(cur);
        if !used_ids.contains_key(&cand) {
            if cur < u32::MAX {
                *next_raw = cur + 1u32;
            }
            return cand;
        }
        if cur < u32::MAX {
            cur += 1u32;
        } else {
            break;
        }
        tries += 1usize;
    }
    ItemId::from_raw(cur)
}

/// Maps a dense `HirItemId` through the `hir_to_item` lookup slice.
fn map_hir_id_slice(table: &[ItemId], hid: HirItemId) -> (id: Option<ItemId>) {
    let idx = hid.as_usize();
    if idx < table.len() {
        Option::Some(table[idx])
    } else {
        Option::None
    }
}

/// Checks whether `item_id` carries built-in attribute `target_kind`.
fn hir_item_has_builtin(
    arena: &HirArena,
    item_id: HirItemId,
    target_kind: BuiltinAttrKind,
) -> (yes: bool) {
    let idx = item_id.as_usize();
    if idx >= arena.items.len() {
        return false;
    }
    let attrs = &arena.items[idx].attrs;
    let mut i: usize = 0usize;
    while i < attrs.len()
        invariant i <= attrs.len()
        decreases attrs.len() - i
    {
        let aid = attrs[i].index() as usize;
        if aid < arena.attrs.len() {
            if let HirAttrKind::Builtin { kind, .. } = &arena.attrs[aid].kind {
                if *kind == target_kind {
                    return true;
                }
            }
        }
        i += 1usize;
    }
    false
}

/// Finds the first `HirItemId` carrying built-in attribute `(target_kind, key_text)`.
fn find_builtin_key_item(
    arena: &HirArena,
    target_kind: BuiltinAttrKind,
    key_text: &str,
) -> (id: Option<HirItemId>) {
    let mut i: usize = 0usize;
    while i < arena.items.len()
        invariant i <= arena.items.len()
        decreases arena.items.len() - i
    {
        let attrs = &arena.items[i].attrs;
        let mut j: usize = 0usize;
        while j < attrs.len()
            invariant j <= attrs.len()
            decreases attrs.len() - j
        {
            let aid = attrs[j].index() as usize;
            if aid < arena.attrs.len() {
                if let HirAttrKind::Builtin { kind, key: Option::Some(k), .. } =
                    &arena.attrs[aid].kind
                {
                    if *kind == target_kind && k.as_str() == key_text {
                        return Option::Some(arena.items[i].id);
                    }
                }
            }
            j += 1usize;
        }
        i += 1usize;
    }
    Option::None
}

/// Summarizes effect flags `(has_div, has_trap, has_alloc, has_world, non_partiality_atom_count)`
/// for `row_id`, keying `alloc` and `world` strictly on `#[lang]`-bound `HirItemId`s.
fn inspect_hir_row(
    arena: &HirArena,
    row_id: HirRowId,
    alloc_item: Option<HirItemId>,
    world_item: Option<HirItemId>,
) -> (bool, bool, bool, bool, usize) {
    match arena.get_row(row_id) {
        Option::None => (false, false, false, false, 0usize),
        Option::Some(r) => {
            let mut has_div = false;
            let mut has_trap = false;
            let mut has_alloc = false;
            let mut has_world = false;
            let mut atom_cnt: usize = 0usize;
            let mut i: usize = 0usize;
            while i < r.atoms.len()
                invariant i <= r.atoms.len() && atom_cnt <= i
                decreases r.atoms.len() - i
            {
                match &r.atoms[i] {
                    EffectAtom::Div => has_div = true,
                    EffectAtom::Trap => has_trap = true,
                    EffectAtom::Named { effect_id, .. } => {
                        atom_cnt += 1usize;
                        if alloc_item == Option::Some(*effect_id) {
                            has_alloc = true;
                        }
                        if world_item == Option::Some(*effect_id) {
                            has_world = true;
                        }
                    }
                    _ => {
                        atom_cnt += 1usize;
                    }
                }
                i += 1usize;
            }
            (has_div, has_trap, has_alloc, has_world, atom_cnt)
        }
    }
}

/// Whether `ty_id` resolves to a machine (non-ghost) integer type.
fn is_machine_int_ty(arena: &HirArena, ty_id: HirTyId) -> bool {
    match arena.get_ty(ty_id) {
        Option::Some(HirType::Int(k)) => match k {
            IntKind::Nat | IntKind::Int => false,
            _ => true,
        },
        _ => false,
    }
}

/// Whether `ty_id` is a `#[lang("seq")]` ADT type.
fn is_seq_ty(arena: &HirArena, ty_id: HirTyId, seq_item: Option<HirItemId>) -> bool {
    match (seq_item, arena.get_ty(ty_id)) {
        (Option::Some(sid), Option::Some(HirType::Adt { item, .. })) => *item == sid,
        _ => false,
    }
}

/// Whether `op` is a trapping checked arithmetic or shift binary operator on machine integers.
fn is_trapping_bin_op(op: HirBinOp) -> bool {
    match op {
        HirBinOp::Add
        | HirBinOp::Sub
        | HirBinOp::Mul
        | HirBinOp::Div
        | HirBinOp::Rem
        | HirBinOp::Shl
        | HirBinOp::Shr => true,
        _ => false,
    }
}

/// Whether `item_id` carries any library `#[attribute(..)]` annotation.
fn hir_item_has_any_library_attr(arena: &HirArena, item_id: HirItemId) -> bool {
    let idx = item_id.as_usize();
    if idx >= arena.items.len() {
        return false;
    }
    let attrs = &arena.items[idx].attrs;
    let mut i: usize = 0usize;
    while i < attrs.len()
        invariant i <= attrs.len()
        decreases attrs.len() - i
    {
        let aid = attrs[i].index() as usize;
        if aid < arena.attrs.len() {
            if let HirAttrKind::Library { .. } = &arena.attrs[aid].kind {
                return true;
            }
        }
        i += 1usize;
    }
    false
}

/// Pushes an expression ID onto `stack` if it has not been stamped in the current traversal.
fn push_expr_if_unvisited(
    eid: HirExprId,
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
) with Alloc {
    let idx = eid.index() as usize;
    if idx < expr_stamp.len() && expr_stamp[idx] != stamp {
        expr_stamp.update(idx, |s| {
            *s = stamp;
        });
        stack.push(eid);
    }
}

/// Pushes expressions embedded in a `HirByStep` onto `stack`.
fn push_by_step_exprs(
    step: &HirByStep,
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
    depth: u32,
) with Alloc
    decreases depth
{
    if depth == 0u32 {
        return;
    }
    match step {
        HirByStep::TacticCall { args, .. } => {
            let mut i: usize = 0usize;
            while i < args.len()
                invariant i <= args.len()
                decreases args.len() - i
            {
                match &args[i] {
                    HirByArg::TermArg(e) | HirByArg::ComptimeVal(e) => {
                        push_expr_if_unvisited(*e, expr_stamp, stamp, stack);
                    }
                    HirByArg::TacArg(nested) => {
                        push_by_step_exprs(nested, expr_stamp, stamp, stack, depth - 1u32);
                    }
                    HirByArg::HintArg { .. } => {}
                }
                i += 1usize;
            }
        }
        HirByStep::LawCall { args, .. } => {
            let mut i: usize = 0usize;
            while i < args.len()
                invariant i <= args.len()
                decreases args.len() - i
            {
                if let Option::Some(e) = args[i] {
                    push_expr_if_unvisited(e, expr_stamp, stamp, stack);
                }
                i += 1usize;
            }
        }
        HirByStep::HypRef { args, .. } => {
            let mut i: usize = 0usize;
            while i < args.len()
                invariant i <= args.len()
                decreases args.len() - i
            {
                push_expr_if_unvisited(args[i], expr_stamp, stamp, stack);
                i += 1usize;
            }
        }
        HirByStep::ProofExpr(e) => {
            push_expr_if_unvisited(*e, expr_stamp, stamp, stack);
        }
    }
}

/// Pushes expressions embedded in a clause list onto `stack`.
fn push_clause_exprs(
    arena: &HirArena,
    clauses: &[HirClauseId],
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
) with Alloc {
    let mut i: usize = 0usize;
    while i < clauses.len()
        invariant i <= clauses.len()
        decreases clauses.len() - i
    {
        if let Option::Some(c) = arena.get_clause(clauses[i]) {
            push_expr_if_unvisited(c.expr, expr_stamp, stamp, stack);
            if let Option::Some(bs) = &c.by_step {
                push_by_step_exprs(bs, expr_stamp, stamp, stack, 16u32);
            }
        }
        i += 1usize;
    }
}

/// Iteratively scans a function body in O(body_exprs) using generation stamps to compute
/// `(expr_count, has_trapping_arith, uses_seq_linear_ops, has_unmarked_rule_citation, has_todo_hole)`.
fn scan_fn_body_metrics(
    arena: &HirArena,
    body_id: HirBodyId,
    seq_item: Option<HirItemId>,
    list_get_item: Option<HirItemId>,
    list_set_item: Option<HirItemId>,
    sim_rule_item: Option<HirItemId>,
    expr_stamp: &mut Vec<u32>,
    cur_stamp: &mut u32,
) -> (usize, bool, bool, bool, bool) with Alloc + Steps {
    let body = match arena.get_body(body_id) {
        Option::Some(b) => b,
        Option::None => return (0usize, false, false, false, false),
    };
    if *cur_stamp == u32::MAX {
        let mut z: usize = 0usize;
        while z < expr_stamp.len()
            invariant z <= expr_stamp.len()
            decreases expr_stamp.len() - z
        {
            expr_stamp.update(z, |s| {
                *s = 0u32;
            });
            z += 1usize;
        }
        *cur_stamp = 1u32;
    } else {
        *cur_stamp += 1u32;
    }
    let stamp = *cur_stamp;

    let mut stack: Vec<HirExprId> = Vec::new();
    push_expr_if_unvisited(body.root, expr_stamp, stamp, &mut stack);

    let mut expr_count: usize = 0usize;
    let mut has_trapping_arith = false;
    let mut uses_seq_linear_ops = false;
    let mut has_unmarked_rule_citation = false;
    let mut has_todo_hole = false;
    let max_iters = arena.exprs.len();
    let mut iters: usize = 0usize;

    while stack.len() > 0usize && iters < max_iters
        invariant iters <= max_iters
        decreases max_iters - iters
    {
        Steps::tick(1u64);
        iters += 1usize;
        let eid = match stack.pop() {
            Option::Some(e) => e,
            Option::None => break,
        };
        let expr = match arena.get_expr(eid) {
            Option::Some(e) => e,
            Option::None => continue,
        };
        if expr_count < usize::MAX {
            expr_count += 1usize;
        }

        match &expr.kind {
            HirExprKind::Todo => {
                has_todo_hole = true;
            }
            HirExprKind::Trap(_) => {
                has_trapping_arith = true;
            }
            HirExprKind::Narrow { expr: inner, .. } => {
                if expr.mode == HirMode::Exec {
                    has_trapping_arith = true;
                }
                push_expr_if_unvisited(*inner, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Binary { op, lhs, rhs, .. } => {
                if expr.mode == HirMode::Exec
                    && is_trapping_bin_op(*op)
                    && is_machine_int_ty(arena, expr.ty)
                {
                    has_trapping_arith = true;
                }
                push_expr_if_unvisited(*lhs, expr_stamp, stamp, &mut stack);
                push_expr_if_unvisited(*rhs, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Unary { op, operand, .. } => {
                if expr.mode == HirMode::Exec
                    && *op == HirUnOp::Neg
                    && is_machine_int_ty(arena, expr.ty)
                {
                    has_trapping_arith = true;
                }
                push_expr_if_unvisited(*operand, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Assign { lhs, rhs, compound } => {
                if expr.mode == HirMode::Exec {
                    if let Option::Some(cop) = compound {
                        if is_trapping_bin_op(*cop) {
                            if let Option::Some(le) = arena.get_expr(*lhs) {
                                if is_machine_int_ty(arena, le.ty) {
                                    has_trapping_arith = true;
                                }
                            }
                        }
                    }
                }
                push_expr_if_unvisited(*lhs, expr_stamp, stamp, &mut stack);
                push_expr_if_unvisited(*rhs, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Index { base, index } => {
                if expr.mode == HirMode::Exec {
                    has_trapping_arith = true;
                }
                if let Option::Some(be) = arena.get_expr(*base) {
                    if is_seq_ty(arena, be.ty, seq_item) {
                        uses_seq_linear_ops = true;
                    }
                }
                push_expr_if_unvisited(*base, expr_stamp, stamp, &mut stack);
                push_expr_if_unvisited(*index, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Slice { base, lo, hi, .. } => {
                if expr.mode == HirMode::Exec {
                    has_trapping_arith = true;
                }
                push_expr_if_unvisited(*base, expr_stamp, stamp, &mut stack);
                if let Option::Some(e) = lo {
                    push_expr_if_unvisited(*e, expr_stamp, stamp, &mut stack);
                }
                if let Option::Some(e) = hi {
                    push_expr_if_unvisited(*e, expr_stamp, stamp, &mut stack);
                }
            }
            HirExprKind::Call { callee, args, .. } => {
                if list_get_item == Option::Some(*callee) || list_set_item == Option::Some(*callee)
                {
                    uses_seq_linear_ops = true;
                }
                if sim_rule_item == Option::Some(*callee) {
                    let mut ai: usize = 0usize;
                    while ai < args.len()
                        invariant ai <= args.len()
                        decreases args.len() - ai
                    {
                        if let Option::Some(ae) = arena.get_expr(args[ai].0) {
                            if let HirExprKind::ItemRef { item, .. } = &ae.kind {
                                if !hir_item_has_any_library_attr(arena, *item) {
                                    has_unmarked_rule_citation = true;
                                }
                            }
                        }
                        ai += 1usize;
                    }
                }
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_expr_if_unvisited(args[ai].0, expr_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirExprKind::Perform { args, .. } => {
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_expr_if_unvisited(args[ai].0, expr_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirExprKind::CallValue { callee_expr, args } => {
                push_expr_if_unvisited(*callee_expr, expr_stamp, stamp, &mut stack);
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_expr_if_unvisited(args[ai].0, expr_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirExprKind::TryOp { expr: inner, .. }
            | HirExprKind::Cast { expr: inner, .. }
            | HirExprKind::Field { base: inner, .. }
            | HirExprKind::Repeat { elem: inner, .. }
            | HirExprKind::GhostBlock(inner) => {
                push_expr_if_unvisited(*inner, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::StructLit { fields, .. } => {
                let mut fi: usize = 0usize;
                while fi < fields.len()
                    invariant fi <= fields.len()
                    decreases fields.len() - fi
                {
                    push_expr_if_unvisited(fields[fi].1, expr_stamp, stamp, &mut stack);
                    fi += 1usize;
                }
            }
            HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) | HirExprKind::Quote { splices: es, .. } => {
                let mut ei: usize = 0usize;
                while ei < es.len()
                    invariant ei <= es.len()
                    decreases es.len() - ei
                {
                    push_expr_if_unvisited(es[ei], expr_stamp, stamp, &mut stack);
                    ei += 1usize;
                }
            }
            HirExprKind::Block { stmts, tail } => {
                let mut si: usize = 0usize;
                while si < stmts.len()
                    invariant si <= stmts.len()
                    decreases stmts.len() - si
                {
                    if let Option::Some(st) = arena.get_stmt(stmts[si]) {
                        match &st.kind {
                            HirStmtKind::Let { init, else_block, .. } => {
                                push_expr_if_unvisited(*init, expr_stamp, stamp, &mut stack);
                                if let Option::Some(eb) = else_block {
                                    push_expr_if_unvisited(*eb, expr_stamp, stamp, &mut stack);
                                }
                            }
                            HirStmtKind::Assert { prop, by_step, .. } => {
                                push_expr_if_unvisited(*prop, expr_stamp, stamp, &mut stack);
                                if let Option::Some(bs) = by_step {
                                    push_by_step_exprs(bs, expr_stamp, stamp, &mut stack, 16u32);
                                }
                            }
                            HirStmtKind::GhostStmt(e)
                            | HirStmtKind::Defer(e)
                            | HirStmtKind::Expr { expr: e, .. } => {
                                push_expr_if_unvisited(*e, expr_stamp, stamp, &mut stack);
                            }
                            HirStmtKind::LocalItem(_) => {}
                        }
                    }
                    si += 1usize;
                }
                if let Option::Some(te) = tail {
                    push_expr_if_unvisited(*te, expr_stamp, stamp, &mut stack);
                }
            }
            HirExprKind::If { cond, then_branch, else_branch } => {
                push_expr_if_unvisited(*cond, expr_stamp, stamp, &mut stack);
                push_expr_if_unvisited(*then_branch, expr_stamp, stamp, &mut stack);
                if let Option::Some(eb) = else_branch {
                    push_expr_if_unvisited(*eb, expr_stamp, stamp, &mut stack);
                }
            }
            HirExprKind::Match { scrutinee, arms } => {
                push_expr_if_unvisited(*scrutinee, expr_stamp, stamp, &mut stack);
                let mut ai: usize = 0usize;
                while ai < arms.len()
                    invariant ai <= arms.len()
                    decreases arms.len() - ai
                {
                    if let Option::Some(g) = arms[ai].guard {
                        push_expr_if_unvisited(g, expr_stamp, stamp, &mut stack);
                    }
                    push_expr_if_unvisited(arms[ai].body, expr_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirExprKind::Loop { invariants, decreases, body: b, .. } => {
                push_clause_exprs(arena, invariants.as_slice(), expr_stamp, stamp, &mut stack);
                if let Option::Some(dc) = decreases {
                    let one: [HirClauseId; 1] = [*dc];
                    push_clause_exprs(arena, one.as_slice(), expr_stamp, stamp, &mut stack);
                }
                push_expr_if_unvisited(*b, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::While { cond, invariants, decreases, body: b, .. } => {
                push_expr_if_unvisited(*cond, expr_stamp, stamp, &mut stack);
                push_clause_exprs(arena, invariants.as_slice(), expr_stamp, stamp, &mut stack);
                if let Option::Some(dc) = decreases {
                    let one: [HirClauseId; 1] = [*dc];
                    push_clause_exprs(arena, one.as_slice(), expr_stamp, stamp, &mut stack);
                }
                push_expr_if_unvisited(*b, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::For { iter_expr, invariants, decreases, body: b, .. } => {
                push_expr_if_unvisited(*iter_expr, expr_stamp, stamp, &mut stack);
                push_clause_exprs(arena, invariants.as_slice(), expr_stamp, stamp, &mut stack);
                if let Option::Some(dc) = decreases {
                    let one: [HirClauseId; 1] = [*dc];
                    push_clause_exprs(arena, one.as_slice(), expr_stamp, stamp, &mut stack);
                }
                push_expr_if_unvisited(*b, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Handle { scrutinee, invariants, arms, .. } => {
                push_expr_if_unvisited(*scrutinee, expr_stamp, stamp, &mut stack);
                push_clause_exprs(arena, invariants.as_slice(), expr_stamp, stamp, &mut stack);
                let mut ai: usize = 0usize;
                while ai < arms.len()
                    invariant ai <= arms.len()
                    decreases arms.len() - ai
                {
                    push_expr_if_unvisited(arms[ai].body, expr_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirExprKind::Resume { value }
            | HirExprKind::Return { value }
            | HirExprKind::Break { value, .. } => {
                if let Option::Some(v) = value {
                    push_expr_if_unvisited(*v, expr_stamp, stamp, &mut stack);
                }
            }
            HirExprKind::Closure { body: cb, clauses, .. } => {
                push_clause_exprs(arena, clauses.as_slice(), expr_stamp, stamp, &mut stack);
                if let Option::Some(cb_node) = arena.get_body(*cb) {
                    push_expr_if_unvisited(cb_node.root, expr_stamp, stamp, &mut stack);
                }
            }
            HirExprKind::Quant { binders, body: qb, .. } => {
                let mut bi: usize = 0usize;
                while bi < binders.len()
                    invariant bi <= binders.len()
                    decreases binders.len() - bi
                {
                    if let HirQuantBinder::Bounded { domain, .. } = &binders[bi] {
                        push_expr_if_unvisited(*domain, expr_stamp, stamp, &mut stack);
                    }
                    bi += 1usize;
                }
                push_expr_if_unvisited(*qb, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Returns { call, expected, .. } => {
                push_expr_if_unvisited(*call, expr_stamp, stamp, &mut stack);
                push_expr_if_unvisited(*expected, expr_stamp, stamp, &mut stack);
            }
            HirExprKind::Calc { start, steps } => {
                push_expr_if_unvisited(*start, expr_stamp, stamp, &mut stack);
                let mut si: usize = 0usize;
                while si < steps.len()
                    invariant si <= steps.len()
                    decreases steps.len() - si
                {
                    push_expr_if_unvisited(steps[si].rhs, expr_stamp, stamp, &mut stack);
                    if let Option::Some(bs) = &steps[si].by_step {
                        push_by_step_exprs(bs, expr_stamp, stamp, &mut stack, 16u32);
                    }
                    si += 1usize;
                }
            }
            HirExprKind::Induction { arms, .. } => {
                let mut ai: usize = 0usize;
                while ai < arms.len()
                    invariant ai <= arms.len()
                    decreases arms.len() - ai
                {
                    push_expr_if_unvisited(arms[ai].body, expr_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirExprKind::ByExpr(bs) => {
                push_by_step_exprs(bs, expr_stamp, stamp, &mut stack, 16u32);
            }
            HirExprKind::LitInt { .. }
            | HirExprKind::LitBool(_)
            | HirExprKind::LitChar(_)
            | HirExprKind::LitStr(_)
            | HirExprKind::Local(_)
            | HirExprKind::Old(_)
            | HirExprKind::ItemRef { .. }
            | HirExprKind::Continue { .. }
            | HirExprKind::Unreachable
            | HirExprKind::Error => {}
        }
    }

    (
        expr_count,
        has_trapping_arith,
        uses_seq_linear_ops,
        has_unmarked_rule_citation,
        has_todo_hole,
    )
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Every `ViewVersion` is compatible with itself.
#[simp]
pub law view_version_compat_refl(v: ViewVersion)
    ensures v.is_compatible_with(v)
    by crush([ViewVersion::is_compatible_with]);

/// `ViewVersion::is_compatible_with` is transitive across minor-version upgrades.
pub law view_version_compat_trans(a: ViewVersion, b: ViewVersion, c: ViewVersion)
    requires a.is_compatible_with(b) && b.is_compatible_with(c)
    ensures a.is_compatible_with(c)
    by crush([ViewVersion::is_compatible_with]);

/// `HirView` always advertises the unstable compiler tier.
#[simp]
pub law hir_view_is_unstable(v: &HirView)
    ensures !v.stability_tier().is_stable()
    by crush([HirView::stability_tier::ensures(v)]);

/// `ItemId` stability across consecutive body-preserving edits composes when paths persist.
pub law item_id_stability_preserves_matching_path(
    b0: Seq<ItemPathBinding>,
    b1: Seq<ItemPathBinding>,
    b2: Seq<ItemPathBinding>,
    i: Nat,
    j: Nat,
    k: Nat,
)
    requires item_id_stable_across_body_edits(b0, b1)
    requires item_id_stable_across_body_edits(b1, b2)
    requires i < b0.len() && j < b1.len() && k < b2.len()
    requires b0.index_at(i).path_digest == b1.index_at(j).path_digest
    requires b1.index_at(j).path_digest == b2.index_at(k).path_digest
    ensures b0.index_at(i).item_id == b2.index_at(k).item_id
    by crush([item_id_stable_across_body_edits]);
