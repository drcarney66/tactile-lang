//! Typed, resolved High-level IR (`Hir`) arena and front-end vocabulary (`compiler/front/hir.tl`).
//!
//! Single reader of the parsed AST: every downstream phase (`effects`,
//! `modes`, `proof_types`, `spec_wf`, `check8`, `expand`, `elab`, `ghost`, `model`, `query`)
//! consumes this resolved, type-annotated arena without re-deriving types or resolutions.
//!
//! Covers:
//! - Compact 32-bit `Copy + Eq + Ord + Hash` arena handles (`HirItemId`, `HirModId`, `HirBodyId`,
//!   `HirExprId`, `HirStmtId`, `HirPatId`, `HirTyId`, `HirLocalId`, `HirRowId`, `HirClauseId`,
//!   `HirAttrId`, `HirFieldId`, `HirVariantId`, `HirGenericId`, `HirLoopId`, `LoanSetId`,
//!   `HirHygieneMark`).
//! - Module visibility (`Private`, `Crate`, `Pub` only), `open` scopes
//!   (`Closed`, `Module`, `Crate`, `Pub`; `ghost fn` defaults to `Module`),
//!   modes (`Exec`, `Ghost`), linearity (`Discardable`, `Linear`), and sizedness (`Sized`,
//!   `Unsized`).
//! - Effect classes (`TailResumptive`, `Control`), canonical `EffectAtom` / `HirEffectRow` (with
//!   explicit `()` empty-row marker, `T::Drop`, `div`, `trap`, and row-variable partiality
//!   exclusion), and `?` lowering mode (`TryLowerKind`).
//! - Integer kinds (`U8..Isize`, ghost `Nat`, ghost `Int`) with exact bounds and `OperandTy`
//!   mapping, `HirType`, `HirExpr`, `HirStmt`, `HirPat`, `HirClause`, `HirByStep`, `HirItem`,
//!   closed 11 `BuiltinAttrKind`s + `AddsMask`, and canonical `FrontDiagCode`s.

use crate::resolve::DefId;
use door::types::{DiagSeverity, Diagnostic, Hint, ObKind, ObLabel, SourceSpan};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use lang::trap::TrapKind;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::{Hash, Hasher};
use std::tools::blake3::Digest;
use tactics_api::attrs::simp;
use tcb::spec::tags::{OperandTy, SurfTag};
use term::names::{Name, NameComponent};

// ---- Compact Arena Handles --------------------------------------------------------------------------

/// Index of a resolved top-level or associated item in `HirArena.items`.
pub struct HirItemId(pub u32);
/// Index of a module node in `HirArena.mods`.
pub struct HirModId(pub u32);
/// Index of a function, law, closure, or const body in `HirArena.bodies`.
pub struct HirBodyId(pub u32);
/// Index of a typed expression in `HirArena.exprs`.
pub struct HirExprId(pub u32);
/// Index of a typed statement in `HirArena.stmts`.
pub struct HirStmtId(pub u32);
/// Index of a typed pattern in `HirArena.pats`.
pub struct HirPatId(pub u32);
/// Index of a canonicalized HIR type in `HirArena.types`.
pub struct HirTyId(pub u32);
/// Index of a local parameter, binding, or hypothesis in `HirArena.locals`.
pub struct HirLocalId(pub u32);
/// Index of an effect row in `HirArena.rows`.
pub struct HirRowId(pub u32);
/// Index of a contract, invariant, or decreases clause in `HirArena.clauses`.
pub struct HirClauseId(pub u32);
/// Index of a resolved attribute in `HirArena.attrs`.
pub struct HirAttrId(pub u32);
/// Index of a struct or variant field in `HirArena.fields`.
pub struct HirFieldId(pub u32);
/// Index of an enum variant in `HirArena.variants`.
pub struct HirVariantId(pub u32);
/// Index of a generic parameter (`T`, `const N`, `effect E`) in `HirArena.generics`.
pub struct HirGenericId(pub u32);
/// Index of a loop or handler cut point in `HirArena.loops`.
pub struct HirLoopId(pub u32);
/// Index of an inferred loan set (or named lifetime fallback) in `HirArena.loan_sets`.
pub struct LoanSetId(pub u32);
/// Per-call hygiene mark attached to identifiers introduced by `quote { .. }` / `comptime` calls.
pub struct HirHygieneMark(pub u32);

impl HirItemId {
    /// Raw 32-bit arena slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
    /// Widens the slot index to `usize`.
    pub open(pub) fn as_usize(self) -> (n: usize) ensures n == (self.0 as usize) { self.0 as usize }
}
impl Copy for HirItemId { open(pub) fn copy(&self) -> (r: HirItemId) ensures r == *self { HirItemId(self.0) } }
impl Clone for HirItemId { open(pub) fn clone(&self) -> (c: HirItemId) ensures c == *self { self.copy() } }
impl Eq for HirItemId {
    open(pub) fn eq(&self, other: &HirItemId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirItemId::eq]);
}
impl Ord for HirItemId {
    open(pub) fn cmp(&self, other: &HirItemId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([HirItemId::cmp]);
    law cmp_antisym(a, b) by crush([HirItemId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([HirItemId::cmp]);
}
impl Hash for HirItemId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

impl HirModId {
    /// Root module handle (`HirModId(0)`).
    pub const ROOT: HirModId = HirModId(0u32);
    /// Raw 32-bit module slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirModId { open(pub) fn copy(&self) -> (r: HirModId) ensures r == *self { HirModId(self.0) } }
impl Clone for HirModId { open(pub) fn clone(&self) -> (c: HirModId) ensures c == *self { self.copy() } }
impl Eq for HirModId {
    open(pub) fn eq(&self, other: &HirModId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirModId::eq]);
}
impl Hash for HirModId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

impl HirBodyId {
    /// Raw 32-bit body slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirBodyId { open(pub) fn copy(&self) -> (r: HirBodyId) ensures r == *self { HirBodyId(self.0) } }
impl Clone for HirBodyId { open(pub) fn clone(&self) -> (c: HirBodyId) ensures c == *self { self.copy() } }
impl Eq for HirBodyId {
    open(pub) fn eq(&self, other: &HirBodyId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirBodyId::eq]);
}

impl HirExprId {
    /// Raw 32-bit expression slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirExprId { open(pub) fn copy(&self) -> (r: HirExprId) ensures r == *self { HirExprId(self.0) } }
impl Clone for HirExprId { open(pub) fn clone(&self) -> (c: HirExprId) ensures c == *self { self.copy() } }
impl Eq for HirExprId {
    open(pub) fn eq(&self, other: &HirExprId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirExprId::eq]);
}

impl HirStmtId {
    /// Raw 32-bit statement slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirStmtId { open(pub) fn copy(&self) -> (r: HirStmtId) ensures r == *self { HirStmtId(self.0) } }
impl Clone for HirStmtId { open(pub) fn clone(&self) -> (c: HirStmtId) ensures c == *self { self.copy() } }
impl Eq for HirStmtId {
    open(pub) fn eq(&self, other: &HirStmtId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirStmtId::eq]);
}

impl HirPatId {
    /// Raw 32-bit pattern slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirPatId { open(pub) fn copy(&self) -> (r: HirPatId) ensures r == *self { HirPatId(self.0) } }
impl Clone for HirPatId { open(pub) fn clone(&self) -> (c: HirPatId) ensures c == *self { self.copy() } }
impl Eq for HirPatId {
    open(pub) fn eq(&self, other: &HirPatId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirPatId::eq]);
}

impl HirTyId {
    /// Raw 32-bit type slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirTyId { open(pub) fn copy(&self) -> (r: HirTyId) ensures r == *self { HirTyId(self.0) } }
impl Clone for HirTyId { open(pub) fn clone(&self) -> (c: HirTyId) ensures c == *self { self.copy() } }
impl Eq for HirTyId {
    open(pub) fn eq(&self, other: &HirTyId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirTyId::eq]);
}
impl Hash for HirTyId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

impl HirLocalId {
    /// Raw 32-bit local slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirLocalId { open(pub) fn copy(&self) -> (r: HirLocalId) ensures r == *self { HirLocalId(self.0) } }
impl Clone for HirLocalId { open(pub) fn clone(&self) -> (c: HirLocalId) ensures c == *self { self.copy() } }
impl Eq for HirLocalId {
    open(pub) fn eq(&self, other: &HirLocalId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirLocalId::eq]);
}
impl Hash for HirLocalId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

impl HirRowId {
    /// Reserved slot index for the canonical empty row `()`.
    pub const EMPTY: HirRowId = HirRowId(0u32);
    /// Raw 32-bit effect-row slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirRowId { open(pub) fn copy(&self) -> (r: HirRowId) ensures r == *self { HirRowId(self.0) } }
impl Clone for HirRowId { open(pub) fn clone(&self) -> (c: HirRowId) ensures c == *self { self.copy() } }
impl Eq for HirRowId {
    open(pub) fn eq(&self, other: &HirRowId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirRowId::eq]);
}

impl HirClauseId {
    /// Raw 32-bit clause slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirClauseId { open(pub) fn copy(&self) -> (r: HirClauseId) ensures r == *self { HirClauseId(self.0) } }
impl Clone for HirClauseId { open(pub) fn clone(&self) -> (c: HirClauseId) ensures c == *self { self.copy() } }
impl Eq for HirClauseId {
    open(pub) fn eq(&self, other: &HirClauseId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirClauseId::eq]);
}

impl HirAttrId {
    /// Raw 32-bit attribute slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirAttrId { open(pub) fn copy(&self) -> (r: HirAttrId) ensures r == *self { HirAttrId(self.0) } }
impl Clone for HirAttrId { open(pub) fn clone(&self) -> (c: HirAttrId) ensures c == *self { self.copy() } }
impl Eq for HirAttrId {
    open(pub) fn eq(&self, other: &HirAttrId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirAttrId::eq]);
}

impl HirFieldId {
    /// Raw 32-bit field slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirFieldId { open(pub) fn copy(&self) -> (r: HirFieldId) ensures r == *self { HirFieldId(self.0) } }
impl Clone for HirFieldId { open(pub) fn clone(&self) -> (c: HirFieldId) ensures c == *self { self.copy() } }
impl Eq for HirFieldId {
    open(pub) fn eq(&self, other: &HirFieldId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirFieldId::eq]);
}

impl HirVariantId {
    /// Raw 32-bit variant slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirVariantId { open(pub) fn copy(&self) -> (r: HirVariantId) ensures r == *self { HirVariantId(self.0) } }
impl Clone for HirVariantId { open(pub) fn clone(&self) -> (c: HirVariantId) ensures c == *self { self.copy() } }
impl Eq for HirVariantId {
    open(pub) fn eq(&self, other: &HirVariantId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirVariantId::eq]);
}

impl HirGenericId {
    /// Raw 32-bit generic parameter slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirGenericId { open(pub) fn copy(&self) -> (r: HirGenericId) ensures r == *self { HirGenericId(self.0) } }
impl Clone for HirGenericId { open(pub) fn clone(&self) -> (c: HirGenericId) ensures c == *self { self.copy() } }
impl Eq for HirGenericId {
    open(pub) fn eq(&self, other: &HirGenericId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirGenericId::eq]);
}

impl HirLoopId {
    /// Raw 32-bit loop/cut slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirLoopId { open(pub) fn copy(&self) -> (r: HirLoopId) ensures r == *self { HirLoopId(self.0) } }
impl Clone for HirLoopId { open(pub) fn clone(&self) -> (c: HirLoopId) ensures c == *self { self.copy() } }
impl Eq for HirLoopId {
    open(pub) fn eq(&self, other: &HirLoopId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirLoopId::eq]);
}

impl LoanSetId {
    /// Reserved empty `'static` loan set (`LoanSetId(0)`).
    pub const STATIC: LoanSetId = LoanSetId(0u32);
    /// Raw 32-bit loan-set slot index.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for LoanSetId { open(pub) fn copy(&self) -> (r: LoanSetId) ensures r == *self { LoanSetId(self.0) } }
impl Clone for LoanSetId { open(pub) fn clone(&self) -> (c: LoanSetId) ensures c == *self { self.copy() } }
impl Eq for LoanSetId {
    open(pub) fn eq(&self, other: &LoanSetId) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([LoanSetId::eq]);
}

impl HirHygieneMark {
    /// Root syntax context mark for hand-written source (`HirHygieneMark(0)`).
    pub const ROOT: HirHygieneMark = HirHygieneMark(0u32);
    /// Raw 32-bit hygiene scope mark.
    pub open(pub) fn index(self) -> (n: u32) ensures n == self.0 { self.0 }
}
impl Copy for HirHygieneMark { open(pub) fn copy(&self) -> (r: HirHygieneMark) ensures r == *self { HirHygieneMark(self.0) } }
impl Clone for HirHygieneMark { open(pub) fn clone(&self) -> (c: HirHygieneMark) ensures c == *self { self.copy() } }
impl Eq for HirHygieneMark {
    open(pub) fn eq(&self, other: &HirHygieneMark) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([HirHygieneMark::eq]);
}
impl Hash for HirHygieneMark {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

// ---- Visibility, Opacity, Mode, Linearity, and Sizedness --------------------------------------------

/// Item and field visibility (the syntax rules: strictly three levels, no `pub(super)`/`pub(in ..)`).
pub enum Visibility {
    /// Visible inside its defining module only.
    Private,
    /// Visible throughout its defining crate (`pub(crate)`).
    Crate,
    /// Publicly visible across crates (`pub`).
    Pub,
}

impl Visibility {
    /// Numeric rank (`0 = Private`, `1 = Crate`, `2 = Pub`).
    pub open(pub) fn rank(self) -> (r: u8)
        ensures r <= 2u8
    {
        match self {
            Visibility::Private => 0u8,
            Visibility::Crate => 1u8,
            Visibility::Pub => 2u8,
        }
    }

    /// Whether an item with this visibility crosses its defining module boundary (`pub` or `pub(crate)`).
    pub open(pub) fn is_module_visible(self) -> (b: bool)
        ensures b <==> (self != Visibility::Private)
    {
        match self {
            Visibility::Private => false,
            Visibility::Crate | Visibility::Pub => true,
        }
    }

    /// Narrower of two visibilities (`min(self, other)`).
    pub open(pub) fn min_with(self, other: Visibility) -> (m: Visibility)
        ensures m.rank() <= self.rank() && m.rank() <= other.rank()
    {
        if self.rank() <= other.rank() { self } else { other }
    }
}

impl Copy for Visibility {
    open(pub) fn copy(&self) -> (r: Visibility) ensures r == *self {
        match self {
            Visibility::Private => Visibility::Private,
            Visibility::Crate => Visibility::Crate,
            Visibility::Pub => Visibility::Pub,
        }
    }
}
impl Clone for Visibility { open(pub) fn clone(&self) -> (c: Visibility) ensures c == *self { self.copy() } }
impl Eq for Visibility {
    open(pub) fn eq(&self, other: &Visibility) -> (b: bool) ensures b <==> (*self == *other) {
        self.copy().rank() == other.copy().rank()
    }
    law eq_spec(a, b) by crush([Visibility::eq, Visibility::rank]);
}

/// Body-unfolding transparency scope.
pub enum OpenScope {
    /// Body is opaque everywhere (default for exec `fn`; laws are always `Closed`).
    Closed,
    /// Body unfolds inside its defining module (`open fn`, or default for `ghost fn`).
    Module,
    /// Body unfolds throughout its defining crate (`open(crate)`).
    Crate,
    /// Body unfolds to all downstream importers (`open(pub)`).
    Pub,
}

impl OpenScope {
    /// Numeric rank (`0 = Closed`, `1 = Module`, `2 = Crate`, `3 = Pub`).
    pub open(pub) fn rank(self) -> (r: u8)
        ensures r <= 3u8
    {
        match self {
            OpenScope::Closed => 0u8,
            OpenScope::Module => 1u8,
            OpenScope::Crate => 2u8,
            OpenScope::Pub => 3u8,
        }
    }

    /// Widest legal `OpenScope` permitted by an item visibility `vis`.
    pub open(pub) fn max_for_visibility(vis: Visibility) -> (s: OpenScope)
        ensures s.rank() >= 1u8
    {
        match vis {
            Visibility::Private => OpenScope::Module,
            Visibility::Crate => OpenScope::Crate,
            Visibility::Pub => OpenScope::Pub,
        }
    }

    /// Whether `self` does not exceed the visibility bound `vis`.
    pub open(pub) fn bounded_by(self, vis: Visibility) -> (ok: bool)
        ensures ok <==> (self.rank() <= OpenScope::max_for_visibility(vis).rank())
    {
        self.rank() <= OpenScope::max_for_visibility(vis).rank()
    }
}

impl Copy for OpenScope {
    open(pub) fn copy(&self) -> (r: OpenScope) ensures r == *self {
        match self {
            OpenScope::Closed => OpenScope::Closed,
            OpenScope::Module => OpenScope::Module,
            OpenScope::Crate => OpenScope::Crate,
            OpenScope::Pub => OpenScope::Pub,
        }
    }
}
impl Clone for OpenScope { open(pub) fn clone(&self) -> (c: OpenScope) ensures c == *self { self.copy() } }
impl Eq for OpenScope {
    open(pub) fn eq(&self, other: &OpenScope) -> (b: bool) ensures b <==> (*self == *other) {
        self.copy().rank() == other.copy().rank()
    }
    law eq_spec(a, b) by crush([OpenScope::eq, OpenScope::rank]);
}

/// Evaluation mode (quantity-1 `Exec` vs quantity-0 `Ghost`).
pub enum HirMode {
    /// Executable code and data surviving to native codegen.
    Exec,
    /// Erased specification, proof, or ghost state (except `linear` tokens carried through Core).
    Ghost,
}

impl HirMode {
    /// Whether this mode is `HirMode::Ghost`.
    pub open(pub) fn is_ghost(self) -> (g: bool) ensures g <==> (self == HirMode::Ghost) {
        match self { HirMode::Ghost => true, HirMode::Exec => false }
    }

    /// Default `OpenScope` for a function declared in mode `self`.
    pub open(pub) fn default_open_scope(self) -> (s: OpenScope)
        ensures match self {
            HirMode::Exec => s == OpenScope::Closed,
            HirMode::Ghost => s == OpenScope::Module,
        }
    {
        match self {
            HirMode::Exec => OpenScope::Closed,
            HirMode::Ghost => OpenScope::Module,
        }
    }
}

impl Copy for HirMode {
    open(pub) fn copy(&self) -> (r: HirMode) ensures r == *self {
        match self { HirMode::Exec => HirMode::Exec, HirMode::Ghost => HirMode::Ghost }
    }
}
impl Clone for HirMode { open(pub) fn clone(&self) -> (c: HirMode) ensures c == *self { self.copy() } }
impl Eq for HirMode {
    open(pub) fn eq(&self, other: &HirMode) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (HirMode::Exec, HirMode::Exec) | (HirMode::Ghost, HirMode::Ghost) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([HirMode::eq]);
}

/// Linearity classification separating `Discard` (non-linear) from `linear` (`?Discard`).
pub enum Linearity {
    /// Implements `Discard` and may go out of scope implicitly (running `T::Drop`).
    Discardable,
    /// Declared `linear` (`!Discard`): must be explicitly consumed on every path (e.g. `PointsTo<T>`).
    Linear,
}

impl Copy for Linearity {
    open(pub) fn copy(&self) -> (r: Linearity) ensures r == *self {
        match self { Linearity::Discardable => Linearity::Discardable, Linearity::Linear => Linearity::Linear }
    }
}
impl Clone for Linearity { open(pub) fn clone(&self) -> (c: Linearity) ensures c == *self { self.copy() } }
impl Eq for Linearity {
    open(pub) fn eq(&self, other: &Linearity) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (Linearity::Discardable, Linearity::Discardable)
            | (Linearity::Linear, Linearity::Linear) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([Linearity::eq]);
}

/// Sizedness classification (only `[T]` and `str` are `Unsized`).
pub enum Sizedness {
    /// Compile-time known size (`T: Sized`).
    Sized,
    /// Dynamically sized (`[T]` or `str`; exec use only behind `&`, `&mut`, `*const`, `*mut`).
    Unsized,
}

impl Copy for Sizedness {
    open(pub) fn copy(&self) -> (r: Sizedness) ensures r == *self {
        match self { Sizedness::Sized => Sizedness::Sized, Sizedness::Unsized => Sizedness::Unsized }
    }
}
impl Clone for Sizedness { open(pub) fn clone(&self) -> (c: Sizedness) ensures c == *self { self.copy() } }
impl Eq for Sizedness {
    open(pub) fn eq(&self, other: &Sizedness) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (Sizedness::Sized, Sizedness::Sized) | (Sizedness::Unsized, Sizedness::Unsized) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([Sizedness::eq]);
}

// ---- Effects & Rows ---------------------------------------------------------------------------------

/// Operation class declared inside an `effect` item.
pub enum EffectClass {
    /// `fn op(..) -> B`: every non-diverging handler path must end in `resume` with no outer `ctl`.
    TailResumptive,
    /// `ctl fn op(..) -> B` (or `-> !`): arm may resume in tail position, exit, or diverge.
    Control,
}

impl Copy for EffectClass {
    open(pub) fn copy(&self) -> (r: EffectClass) ensures r == *self {
        match self {
            EffectClass::TailResumptive => EffectClass::TailResumptive,
            EffectClass::Control => EffectClass::Control,
        }
    }
}
impl Clone for EffectClass { open(pub) fn clone(&self) -> (c: EffectClass) ensures c == *self { self.copy() } }
impl Eq for EffectClass {
    open(pub) fn eq(&self, other: &EffectClass) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (EffectClass::TailResumptive, EffectClass::TailResumptive)
            | (EffectClass::Control, EffectClass::Control) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([EffectClass::eq]);
}

/// One atomic member of an effect row.
pub enum EffectAtom {
    /// Concrete declared effect (optionally generic, e.g. `Diag`, `Alloc`, `World`, `Fail<ParseErr>`).
    Named {
        /// Resolved `effect` item handle.
        effect_id: HirItemId,
        /// Type arguments preserved from surface syntax (never dropped).
        args: Vec<HirTyId>,
    },
    /// Lexical generic row parameter (`effect E`, ranging over rows without `div`/`trap`).
    RowVar(HirGenericId),
    /// Trait associated effect (`Self::E` or `I::E`, ranging over rows without `div`/`trap`).
    AssocEffect {
        /// Receiver/implementing type.
        self_ty: HirTyId,
        /// Trait declaring the associated effect.
        trait_id: HirItemId,
        /// Associated effect name (e.g. `E`).
        assoc: Name,
    },
    /// Lang-provided structural drop effect `T::Drop` (ranging over rows without `div`/`trap`).
    DropOf(HirTyId),
    /// Built-in non-termination effect `div` (fuel-indexed model; never inside a row variable).
    Div,
    /// Built-in hardware/checked trap effect `trap` (`Outcome<T>` model; never inside a row variable).
    Trap,
}

impl Drop for EffectAtom {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            EffectAtom::Named { effect_id: _, args } => { let _ = args; }
            EffectAtom::AssocEffect { self_ty: _, trait_id: _, assoc } => { let _ = assoc; }
            EffectAtom::RowVar(_) | EffectAtom::DropOf(_) | EffectAtom::Div | EffectAtom::Trap => {}
        }
    }
}

impl Clone for EffectAtom {
    effect E = Alloc;
    fn clone(&self) -> (c: EffectAtom) with Alloc
        ensures c == *self
    {
        match self {
            EffectAtom::Named { effect_id, args } => {
                let mut cloned_args: Vec<HirTyId> = Vec::with_capacity(args.len());
                for i in 0usize..args.len()
                    invariant cloned_args.len() == i
                {
                    cloned_args.push(args[i]);
                }
                EffectAtom::Named { effect_id: *effect_id, args: cloned_args }
            }
            EffectAtom::RowVar(gid) => EffectAtom::RowVar(*gid),
            EffectAtom::AssocEffect { self_ty, trait_id, assoc } => EffectAtom::AssocEffect {
                self_ty: *self_ty,
                trait_id: *trait_id,
                assoc: assoc.clone(),
            },
            EffectAtom::DropOf(ty) => EffectAtom::DropOf(*ty),
            EffectAtom::Div => EffectAtom::Div,
            EffectAtom::Trap => EffectAtom::Trap,
        }
    }
}

impl Eq for EffectAtom {
    fn eq(&self, other: &EffectAtom) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                EffectAtom::Named { effect_id: e1, args: a1 },
                EffectAtom::Named { effect_id: e2, args: a2 },
            ) => {
                if !e1.eq(e2) || a1.len() != a2.len() {
                    return false;
                }
                for i in 0usize..a1.len() {
                    if !a1[i].eq(&a2[i]) {
                        return false;
                    }
                }
                true
            }
            (EffectAtom::RowVar(g1), EffectAtom::RowVar(g2)) => g1.eq(g2),
            (
                EffectAtom::AssocEffect { self_ty: s1, trait_id: t1, assoc: n1 },
                EffectAtom::AssocEffect { self_ty: s2, trait_id: t2, assoc: n2 },
            ) => s1.eq(s2) && t1.eq(t2) && n1.eq(n2),
            (EffectAtom::DropOf(t1), EffectAtom::DropOf(t2)) => t1.eq(t2),
            (EffectAtom::Div, EffectAtom::Div) => true,
            (EffectAtom::Trap, EffectAtom::Trap) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([EffectAtom::eq::ensures(&a, &b)]);
}

impl EffectAtom {
    /// Whether this atom is built-in `div` or `trap`.
    pub open(pub) fn is_partiality(&self) -> (p: bool)
        ensures p <==> (match self { EffectAtom::Div | EffectAtom::Trap => true, _ => false })
    {
        match self {
            EffectAtom::Div | EffectAtom::Trap => true,
            _ => false,
        }
    }

    /// Whether this atom is a row variable (`effect E`, `Self::E`, or `T::Drop`).
    pub open(pub) fn is_row_var(&self) -> (rv: bool)
        ensures rv <==> (match self {
            EffectAtom::RowVar(_) | EffectAtom::AssocEffect { .. } | EffectAtom::DropOf(_) => true,
            _ => false,
        })
    {
        match self {
            EffectAtom::RowVar(_) | EffectAtom::AssocEffect { .. } | EffectAtom::DropOf(_) => true,
            _ => false,
        }
    }
}

/// Effect row attached to a function, closure, law, or `Fn*` bound.
pub struct HirEffectRow {
    /// Deduplicated set of effect atoms (written order preserved; `div` then `trap` printed last).
    pub atoms: Vec<EffectAtom>,
    /// True when written explicitly as `with ()` (pinning a private item/closure to empty).
    pub explicit_empty: bool,
    /// Span of the written `with ..` clause, or `Option::None` when omitted.
    pub written_span: Option<SourceSpan>,
    /// True when this row was inferred on a private item rather than explicitly written.
    pub is_inferred: bool,
}

impl Drop for HirEffectRow {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirEffectRow { atoms, explicit_empty: _, written_span: _, is_inferred: _ } = self;
        let _ = atoms;
    }
}

impl Clone for HirEffectRow {
    effect E = Alloc;
    fn clone(&self) -> (c: HirEffectRow) with Alloc
        ensures c.explicit_empty == self.explicit_empty && c.is_inferred == self.is_inferred
    {
        let mut atoms: Vec<EffectAtom> = Vec::with_capacity(self.atoms.len());
        for i in 0usize..self.atoms.len()
            invariant atoms.len() == i
        {
            atoms.push(self.atoms[i].clone());
        }
        HirEffectRow {
            atoms,
            explicit_empty: self.explicit_empty,
            written_span: match self.written_span {
                Option::Some(sp) => Option::Some(sp.copy()),
                Option::None => Option::None,
            },
            is_inferred: self.is_inferred,
        }
    }
}

impl HirEffectRow {
    /// Constructs an empty pure effect row (`with ()` when `explicit_empty == true`).
    pub fn empty(explicit_empty: bool, written_span: Option<SourceSpan>, is_inferred: bool) -> (r: HirEffectRow)
        ensures r.atoms.len() == 0usize
            && r.explicit_empty == explicit_empty
            && r.is_inferred == is_inferred
    {
        HirEffectRow {
            atoms: Vec::new(),
            explicit_empty,
            written_span,
            is_inferred,
        }
    }

    /// Whether `self` contains an atom equal to `target`.
    pub fn contains(&self, target: &EffectAtom) -> (found: bool)
        ensures true
    {
        for i in 0usize..self.atoms.len() {
            if self.atoms[i].eq(target) {
                return true;
            }
        }
        false
    }

    /// Whether `self` contains `EffectAtom::Div`.
    pub fn has_div(&self) -> (has: bool)
        ensures has <==> atoms_has_div(self.atoms.view())
    {
        self.contains(&EffectAtom::Div)
    }

    /// Whether `self` contains `EffectAtom::Trap`.
    pub fn has_trap(&self) -> (has: bool)
        ensures has <==> atoms_has_trap(self.atoms.view())
    {
        self.contains(&EffectAtom::Trap)
    }

    /// Whether `self` is valid for instantiating a row variable (no `div` and no `trap`).
    pub fn is_row_var_safe(&self) -> (safe: bool)
        ensures safe <==> atoms_row_var_safe(self.atoms.view())
    {
        !self.has_div() && !self.has_trap()
    }

    /// Deduplicates `self.atoms` while preserving written order of named/row-var entries and
    /// placing `div` then `trap` last.
    pub fn canonicalize(&mut self) with Alloc
        ensures self.atoms.len() <= old(self).atoms.len()
    {
        let mut out: Vec<EffectAtom> = Vec::with_capacity(self.atoms.len());
        let mut saw_div = false;
        let mut saw_trap = false;
        for i in 0usize..self.atoms.len() {
            let atom = &self.atoms[i];
            match atom {
                EffectAtom::Div => {
                    saw_div = true;
                }
                EffectAtom::Trap => {
                    saw_trap = true;
                }
                _ => {
                    let mut dup = false;
                    for j in 0usize..out.len() {
                        if out[j].eq(atom) {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        out.push(atom.clone());
                    }
                }
            }
        }
        if saw_div {
            out.push(EffectAtom::Div);
        }
        if saw_trap {
            out.push(EffectAtom::Trap);
        }
        self.atoms = out;
    }

    /// Inserts `atom` into `self` if absent, preserving canonical `div`/`trap`-last order.
    pub fn insert_atom(&mut self, atom: EffectAtom) with Alloc
        ensures true
    {
        if self.contains(&atom) {
            return;
        }
        self.atoms.push(atom);
        self.canonicalize();
    }
}

/// Ghost predicate: `atoms` contains `EffectAtom::Div`.
pub open(pub) ghost fn atoms_has_div(atoms: Seq<EffectAtom>) -> bool {
    exists i in 0..atoms.len() { atoms.index_at(i) == EffectAtom::Div }
}

/// Ghost predicate: `atoms` contains `EffectAtom::Trap`.
pub open(pub) ghost fn atoms_has_trap(atoms: Seq<EffectAtom>) -> bool {
    exists i in 0..atoms.len() { atoms.index_at(i) == EffectAtom::Trap }
}

/// Ghost predicate: `atoms` is a valid instantiation of a row variable (`effect E`, `Self::E`,
/// `T::Drop`), containing neither `div` nor `trap`.
pub open(pub) ghost fn atoms_row_var_safe(atoms: Seq<EffectAtom>) -> bool {
    !atoms_has_div(atoms) && !atoms_has_trap(atoms)
}

/// How a postfix `?` expression lowers under the innermost enclosing `fn` or closure.
pub enum TryLowerKind {
    /// Innermost exec result type implements `Try`: early `return` from that `fn` or closure.
    EarlyReturn {
        /// Residual type extracted by `Try::Residual`.
        residual_ty: HirTyId,
    },
    /// Innermost exec result type does not implement `Try`: performs `Fail::fail(r)` in its row.
    PerformFail {
        /// Residual type `R` passed to `Fail::<R>::fail(r)`.
        residual_ty: HirTyId,
    },
    /// Invalid `?` site (for example `error[try-ghost-result]` or unconstrained closure return type).
    Error,
}

impl Copy for TryLowerKind {
    open(pub) fn copy(&self) -> (r: TryLowerKind) ensures r == *self {
        match self {
            TryLowerKind::EarlyReturn { residual_ty } => TryLowerKind::EarlyReturn { residual_ty: *residual_ty },
            TryLowerKind::PerformFail { residual_ty } => TryLowerKind::PerformFail { residual_ty: *residual_ty },
            TryLowerKind::Error => TryLowerKind::Error,
        }
    }
}
impl Clone for TryLowerKind { open(pub) fn clone(&self) -> (c: TryLowerKind) ensures c == *self { self.copy() } }
impl Eq for TryLowerKind {
    open(pub) fn eq(&self, other: &TryLowerKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (TryLowerKind::EarlyReturn { residual_ty: a }, TryLowerKind::EarlyReturn { residual_ty: b }) => *a == *b,
            (TryLowerKind::PerformFail { residual_ty: a }, TryLowerKind::PerformFail { residual_ty: b }) => *a == *b,
            (TryLowerKind::Error, TryLowerKind::Error) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([TryLowerKind::eq]);
}

// ---- Integer Kinds, Types, and Loans ----------------------------------------------------------------

/// Machine and mathematical ghost integer kinds.
pub enum IntKind {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
    /// Ghost mathematical natural numbers (`>= 0`).
    Nat,
    /// Ghost mathematical unbounded integers.
    Int,
}

impl IntKind {
    /// Whether this integer kind is a fixed-width machine integer (`U8..Isize`).
    pub open(pub) fn is_machine(self) -> (m: bool)
        ensures m <==> (self != IntKind::Nat && self != IntKind::Int)
    {
        match self {
            IntKind::Nat | IntKind::Int => false,
            _ => true,
        }
    }

    /// Whether this integer kind is signed (`I8..Isize` or mathematical `Int`).
    pub open(pub) fn is_signed(self) -> (s: bool)
        ensures s <==> (match self {
            IntKind::I8 | IntKind::I16 | IntKind::I32 | IntKind::I64 | IntKind::Isize | IntKind::Int => true,
            _ => false,
        })
    {
        match self {
            IntKind::I8 | IntKind::I16 | IntKind::I32 | IntKind::I64 | IntKind::Isize | IntKind::Int => true,
            _ => false,
        }
    }

    /// Bit width of a machine integer kind on 64-bit targets (`Option::None` for `Nat`/`Int`).
    pub open(pub) fn bit_width(self) -> (w: Option<u32>)
        ensures match w {
            Option::Some(b) => b == 8u32 || b == 16u32 || b == 32u32 || b == 64u32,
            Option::None => !self.is_machine(),
        }
    {
        match self {
            IntKind::U8 | IntKind::I8 => Option::Some(8u32),
            IntKind::U16 | IntKind::I16 => Option::Some(16u32),
            IntKind::U32 | IntKind::I32 => Option::Some(32u32),
            IntKind::U64 | IntKind::Usize | IntKind::I64 | IntKind::Isize => Option::Some(64u32),
            IntKind::Nat | IntKind::Int => Option::None,
        }
    }

    /// Maps a machine integer kind to its `OperandTy` (`Option::None` for ghost `Nat`/`Int`).
    pub open(pub) fn to_operand_ty(self) -> (op: Option<OperandTy>)
        ensures op.is_some() <==> self.is_machine()
    {
        match self {
            IntKind::U8 => Option::Some(OperandTy::U8),
            IntKind::U16 => Option::Some(OperandTy::U16),
            IntKind::U32 => Option::Some(OperandTy::U32),
            IntKind::U64 => Option::Some(OperandTy::U64),
            IntKind::Usize => Option::Some(OperandTy::Usize),
            IntKind::I8 => Option::Some(OperandTy::I8),
            IntKind::I16 => Option::Some(OperandTy::I16),
            IntKind::I32 => Option::Some(OperandTy::I32),
            IntKind::I64 => Option::Some(OperandTy::I64),
            IntKind::Isize => Option::Some(OperandTy::Isize),
            IntKind::Nat | IntKind::Int => Option::None,
        }
    }

    /// Exact minimum representable `Int` value for a machine integer kind (`0` for unsigned/Nat).
    pub open(pub) ghost fn min_int(self) -> Int {
        match self {
            IntKind::U8 | IntKind::U16 | IntKind::U32 | IntKind::U64 | IntKind::Usize | IntKind::Nat => 0,
            IntKind::I8 => -128,
            IntKind::I16 => -32768,
            IntKind::I32 => -2147483648,
            IntKind::I64 | IntKind::Isize => -9223372036854775808,
            IntKind::Int => 0,
        }
    }

    /// Exact maximum representable `Int` value for a machine integer kind.
    pub open(pub) ghost fn max_int(self) -> Int {
        match self {
            IntKind::U8 => 255,
            IntKind::U16 => 65535,
            IntKind::U32 => 4294967295,
            IntKind::U64 | IntKind::Usize => 18446744073709551615,
            IntKind::I8 => 127,
            IntKind::I16 => 32767,
            IntKind::I32 => 2147483647,
            IntKind::I64 | IntKind::Isize => 9223372036854775807,
            IntKind::Nat | IntKind::Int => 0,
        }
    }
}

impl Copy for IntKind {
    open(pub) fn copy(&self) -> (r: IntKind) ensures r == *self {
        match self {
            IntKind::U8 => IntKind::U8, IntKind::U16 => IntKind::U16, IntKind::U32 => IntKind::U32,
            IntKind::U64 => IntKind::U64, IntKind::Usize => IntKind::Usize,
            IntKind::I8 => IntKind::I8, IntKind::I16 => IntKind::I16, IntKind::I32 => IntKind::I32,
            IntKind::I64 => IntKind::I64, IntKind::Isize => IntKind::Isize,
            IntKind::Nat => IntKind::Nat, IntKind::Int => IntKind::Int,
        }
    }
}
impl Clone for IntKind { open(pub) fn clone(&self) -> (c: IntKind) ensures c == *self { self.copy() } }
impl Eq for IntKind {
    open(pub) fn eq(&self, other: &IntKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (IntKind::U8, IntKind::U8) | (IntKind::U16, IntKind::U16) | (IntKind::U32, IntKind::U32)
            | (IntKind::U64, IntKind::U64) | (IntKind::Usize, IntKind::Usize)
            | (IntKind::I8, IntKind::I8) | (IntKind::I16, IntKind::I16) | (IntKind::I32, IntKind::I32)
            | (IntKind::I64, IntKind::I64) | (IntKind::Isize, IntKind::Isize)
            | (IntKind::Nat, IntKind::Nat) | (IntKind::Int, IntKind::Int) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([IntKind::eq]);
}

/// Origin entry inside an inferred loan set (or fallback named lifetime `'r`).
pub enum LoanOrigin {
    /// `'static` empty loan origin.
    Static,
    /// Borrows both the referent and carried loans of `&T` parameter `param`.
    ParamRef(HirLocalId),
    /// Borrows only carried loans of parameter `param` (`from *p`, or by-value / `&mut` parameter).
    ParamCarried(HirLocalId),
    /// Named Rust-lifetime fallback `'r`.
    NamedLifetime(Name),
}

impl Drop for LoanOrigin {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            LoanOrigin::NamedLifetime(n) => { let _ = n; }
            LoanOrigin::Static | LoanOrigin::ParamRef(_) | LoanOrigin::ParamCarried(_) => {}
        }
    }
}

/// Loan set attached to a shared borrow `&T` or `&`-holding type.
pub struct LoanSet {
    /// Contributing parameter/lifetime origins (empty denotes `'static`).
    pub origins: Vec<LoanOrigin>,
    /// True when explicitly narrowed via a `from ..` clause on the signature.
    pub explicit_from: bool,
}

impl Drop for LoanSet {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoanSet { origins, explicit_from: _ } = self;
        let _ = origins;
    }
}

/// Canonical HIR type.
pub enum HirType {
    /// Machine integer (`U8..Isize`) or ghost `Nat`/`Int`.
    Int(IntKind),
    /// Executable and decidable `bool`.
    Bool,
    /// Unicode scalar `char`.
    Char,
    /// Unsized UTF-8 string slice `str` (`!Sized`, ghost `Seq<u8>`).
    Str,
    /// Unit `()`.
    Unit,
    /// Uninhabited diverging type `!`.
    Never,
    /// Unsized slice `[T]` (`!Sized`, ghost `Seq<T>`).
    Slice(HirTyId),
    /// Fixed-length array `[T; N]`; `len` is [`ARRAY_LEN_UNKNOWN`] when `N` is not a known constant.
    Array { elem: HirTyId, len: u64 },
    /// Tuple `(T0, T1, ..)`.
    Tuple(Vec<HirTyId>),
    /// First-class frozen shared borrow `&T` carrying loan set `loan_set`.
    Ref { inner: HirTyId, loan_set: LoanSetId },
    /// Second-class exclusive mutable borrow `&mut T` (copy-in/copy-out in Core).
    MutRef(HirTyId),
    /// Raw pointer `*const T` or `*mut T` (exec address; permissions via linear ghost tokens).
    RawPtr { mutable: bool, inner: HirTyId },
    /// Nominal `struct`, `enum`, or `#[prim]`/`#[kernel]` type applied to type arguments.
    Adt { item: HirItemId, args: Vec<HirTyId> },
    /// Generic type parameter `T`.
    GenericParam(HirGenericId),
    /// Trait associated type `<SelfTy as Trait>::Name`.
    AssocType { self_ty: HirTyId, trait_id: HirItemId, name: Name },
    /// Pure ghost mathematical function value `ghost fn(A1, ..) -> B`.
    GhostFn { params: Vec<HirTyId>, ret: HirTyId },
    /// Concrete closure type (second-class if `captures_mut || captures_nonstatic_cap`).
    Closure {
        body: HirBodyId,
        captures_mut: bool,
        captures_nonstatic_cap: bool,
        params: Vec<HirTyId>,
        ret: HirTyId,
        row: HirRowId,
    },
    /// Proposition-indexed proof witness `Proof[P]`.
    Proof(HirExprId),
    /// Ghost proposition type `Prop` (distinct from `bool`).
    Prop,
    /// Error recovery sentinel preventing cascading type errors.
    Error,
}

impl Drop for HirType {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirType::Tuple(ts) => { let _ = ts; }
            HirType::Adt { item: _, args } => { let _ = args; }
            HirType::AssocType { self_ty: _, trait_id: _, name } => { let _ = name; }
            HirType::GhostFn { params, ret: _ } => { let _ = params; }
            HirType::Closure { body: _, captures_mut: _, captures_nonstatic_cap: _, params, ret: _, row: _ } => {
                let _ = params;
            }
            _ => {}
        }
    }
}

impl HirType {
    /// Whether this type is one of Tactile's two `!Sized` types (`[T]` or `str`).
    pub open(pub) fn is_unsized_primitive(&self) -> (u: bool)
        ensures u <==> (match self { HirType::Slice(_) | HirType::Str => true, _ => false })
    {
        match self {
            HirType::Slice(_) | HirType::Str => true,
            _ => false,
        }
    }

    /// Whether this type is a second-class `&mut T`.
    pub open(pub) fn is_mut_ref(&self) -> (m: bool)
        ensures m <==> (match self { HirType::MutRef(_) => true, _ => false })
    {
        match self {
            HirType::MutRef(_) => true,
            _ => false,
        }
    }

    /// Whether this type is `Proof[P]`.
    pub open(pub) fn is_proof(&self) -> (p: bool)
        ensures p <==> (match self { HirType::Proof(_) => true, _ => false })
    {
        match self {
            HirType::Proof(_) => true,
            _ => false,
        }
    }
}

// ---- Clauses, Proof Steps, Patterns, Statements, and Expressions ------------------------------------

/// Specification/contract clause kind.
pub enum ClauseKind {
    /// Precondition `requires [name:] P`.
    Requires,
    /// No-trap condition `ok_if [name:] Q [by J]` on `trap` functions.
    OkIf,
    /// Normal-return postcondition `ensures [name:] P [by J]`.
    Ensures,
    /// `ctl` abort-exit postcondition `exits [name:] X [by J]`.
    Exits,
    /// Termination measure `decreases M [by J]`.
    Decreases,
    /// Loop, handler, or struct `invariant [name:] P [by J]`.
    Invariant,
}

impl ClauseKind {
    /// Canonical clause ordering rank on `fn`/`law`/closure signatures (the syntax rules `error[clause-order]`).
    pub open(pub) fn sig_order_rank(self) -> (r: u8)
        ensures r <= 5u8
    {
        match self {
            ClauseKind::Requires => 0u8,
            ClauseKind::OkIf => 1u8,
            ClauseKind::Ensures => 2u8,
            ClauseKind::Exits => 3u8,
            ClauseKind::Decreases => 4u8,
            ClauseKind::Invariant => 5u8,
        }
    }
}

impl Copy for ClauseKind {
    open(pub) fn copy(&self) -> (r: ClauseKind) ensures r == *self {
        match self {
            ClauseKind::Requires => ClauseKind::Requires,
            ClauseKind::OkIf => ClauseKind::OkIf,
            ClauseKind::Ensures => ClauseKind::Ensures,
            ClauseKind::Exits => ClauseKind::Exits,
            ClauseKind::Decreases => ClauseKind::Decreases,
            ClauseKind::Invariant => ClauseKind::Invariant,
        }
    }
}
impl Clone for ClauseKind { open(pub) fn clone(&self) -> (c: ClauseKind) ensures c == *self { self.copy() } }
impl Eq for ClauseKind {
    open(pub) fn eq(&self, other: &ClauseKind) -> (b: bool) ensures b <==> (*self == *other) {
        self.copy().sig_order_rank() == other.copy().sig_order_rank()
    }
    law eq_spec(a, b) by crush([ClauseKind::eq, ClauseKind::sig_order_rank]);
}

/// Argument inside a `by` tactic call.
pub enum HirByArg {
    /// Hint argument (`Hint` / `&[Hint]`, including `f`, `f::eq`, `f::body`, `L(args)`, `h(k)`).
    HintArg {
        /// Resolved hint descriptor.
        hint: Hint,
        /// True when written as `f::body` (marking an explicitly body-dependent law).
        is_body_hint: bool,
        /// Target item referenced by `f`, `f::eq`, or `f::body`, if any.
        target_item: Option<HirItemId>,
        /// Source span of the hint.
        span: SourceSpan,
    },
    /// Term argument (`Term` / `&[Term]`).
    TermArg(HirExprId),
    /// Nested tactic combinator argument (`Tac` / `&[Tac]`).
    TacArg(HirByStep),
    /// Comptime scalar value argument.
    ComptimeVal(HirExprId),
}

impl Drop for HirByArg {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirByArg::HintArg { hint, is_body_hint: _, target_item: _, span: _ } => { let _ = hint; }
            HirByArg::TacArg(step) => { let _ = step; }
            HirByArg::TermArg(_) | HirByArg::ComptimeVal(_) => {}
        }
    }
}

/// Elaborated justification after `by`.
pub enum HirByStep {
    /// Call to a `#[tactic] fn` resolved in scope or `[proof] tactics`.
    TacticCall {
        head: HirItemId,
        args: Vec<HirByArg>,
        /// True when the surface wrote empty `()` or trailing `[]` (refused by `--check`).
        had_empty_call_form: bool,
        span: SourceSpan,
    },
    /// Direct law call (`by G::assoc`, `by G::assoc(_, a, _)`, `by L(x).lo`).
    LawCall {
        law_item: HirItemId,
        /// `Option::None` denotes a `_` hole; empty `args` with `bare_path == true` denotes a bare law path.
        args: Vec<Option<HirExprId>>,
        bare_path: bool,
        proj: Option<Name>,
        span: SourceSpan,
    },
    /// Local hypothesis reference (`by h`, `by h.lo`, `by h(k, l)`).
    HypRef {
        local: HirLocalId,
        args: Vec<HirExprId>,
        proj: Option<Name>,
        span: SourceSpan,
    },
    /// Proof block `{ .. }`, `calc { .. }`, or `forall .. { .. }` after `assert` or a `calc` step.
    ProofExpr(HirExprId),
}

impl Drop for HirByStep {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirByStep::TacticCall { head: _, args, had_empty_call_form: _, span: _ } => { let _ = args; }
            HirByStep::LawCall { law_item: _, args, bare_path: _, proj, span: _ } => { let _ = (args, proj); }
            HirByStep::HypRef { local: _, args, proj, span: _ } => { let _ = (args, proj); }
            HirByStep::ProofExpr(_) => {}
        }
    }
}

/// Single contract, invariant, or decreases clause in `HirArena.clauses`.
pub struct HirClause {
    pub id: HirClauseId,
    pub kind: ClauseKind,
    /// Optional explicit label (`requires h:`, `ensures bounds:`, `invariant zeros:`).
    pub label: Option<Name>,
    /// Clause expression (ghost mode).
    pub expr: HirExprId,
    /// Optional `by J` justification attached directly to this clause.
    pub by_step: Option<HirByStep>,
    pub span: SourceSpan,
}

impl Drop for HirClause {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirClause { id: _, kind: _, label, expr: _, by_step, span: _ } = self;
        let _ = (label, by_step);
    }
}

/// Operator classification for ghost specification arithmetic vs exec arithmetic.
pub enum HirBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
    Iff,
    Append,
}

impl Copy for HirBinOp {
    open(pub) fn copy(&self) -> (r: HirBinOp) ensures r == *self {
        match self {
            HirBinOp::Add => HirBinOp::Add, HirBinOp::Sub => HirBinOp::Sub, HirBinOp::Mul => HirBinOp::Mul,
            HirBinOp::Div => HirBinOp::Div, HirBinOp::Rem => HirBinOp::Rem, HirBinOp::Shl => HirBinOp::Shl,
            HirBinOp::Shr => HirBinOp::Shr, HirBinOp::BitAnd => HirBinOp::BitAnd, HirBinOp::BitOr => HirBinOp::BitOr,
            HirBinOp::BitXor => HirBinOp::BitXor, HirBinOp::Eq => HirBinOp::Eq, HirBinOp::Ne => HirBinOp::Ne,
            HirBinOp::Lt => HirBinOp::Lt, HirBinOp::Le => HirBinOp::Le, HirBinOp::Gt => HirBinOp::Gt,
            HirBinOp::Ge => HirBinOp::Ge, HirBinOp::And => HirBinOp::And, HirBinOp::Or => HirBinOp::Or,
            HirBinOp::Implies => HirBinOp::Implies, HirBinOp::Iff => HirBinOp::Iff,
            HirBinOp::Append => HirBinOp::Append,
        }
    }
}
impl Clone for HirBinOp { open(pub) fn clone(&self) -> (c: HirBinOp) ensures c == *self { self.copy() } }
impl Eq for HirBinOp {
    open(pub) fn eq(&self, other: &HirBinOp) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (HirBinOp::Add, HirBinOp::Add) | (HirBinOp::Sub, HirBinOp::Sub)
            | (HirBinOp::Mul, HirBinOp::Mul) | (HirBinOp::Div, HirBinOp::Div)
            | (HirBinOp::Rem, HirBinOp::Rem) | (HirBinOp::Shl, HirBinOp::Shl)
            | (HirBinOp::Shr, HirBinOp::Shr) | (HirBinOp::BitAnd, HirBinOp::BitAnd)
            | (HirBinOp::BitOr, HirBinOp::BitOr) | (HirBinOp::BitXor, HirBinOp::BitXor)
            | (HirBinOp::Eq, HirBinOp::Eq) | (HirBinOp::Ne, HirBinOp::Ne)
            | (HirBinOp::Lt, HirBinOp::Lt) | (HirBinOp::Le, HirBinOp::Le)
            | (HirBinOp::Gt, HirBinOp::Gt) | (HirBinOp::Ge, HirBinOp::Ge)
            | (HirBinOp::And, HirBinOp::And) | (HirBinOp::Or, HirBinOp::Or)
            | (HirBinOp::Implies, HirBinOp::Implies) | (HirBinOp::Iff, HirBinOp::Iff)
            | (HirBinOp::Append, HirBinOp::Append) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([HirBinOp::eq]);
}

/// Unary operator in HIR expressions.
pub enum HirUnOp {
    Neg,
    Not,
    Deref,
    Ref,
    MutRef,
}

impl Copy for HirUnOp {
    open(pub) fn copy(&self) -> (r: HirUnOp) ensures r == *self {
        match self {
            HirUnOp::Neg => HirUnOp::Neg, HirUnOp::Not => HirUnOp::Not,
            HirUnOp::Deref => HirUnOp::Deref, HirUnOp::Ref => HirUnOp::Ref,
            HirUnOp::MutRef => HirUnOp::MutRef,
        }
    }
}
impl Clone for HirUnOp { open(pub) fn clone(&self) -> (c: HirUnOp) ensures c == *self { self.copy() } }
impl Eq for HirUnOp {
    open(pub) fn eq(&self, other: &HirUnOp) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (HirUnOp::Neg, HirUnOp::Neg) | (HirUnOp::Not, HirUnOp::Not)
            | (HirUnOp::Deref, HirUnOp::Deref) | (HirUnOp::Ref, HirUnOp::Ref)
            | (HirUnOp::MutRef, HirUnOp::MutRef) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([HirUnOp::eq]);
}

/// Relation head of a `calc` step.
pub enum CalcRel {
    /// Built-in binary relation operator (`==`, `!=`, `<`, `<=`, `>`, `>=`, `==>`, `<==>`).
    Op(HirBinOp),
    /// Method relation `.rel(rhs)` composed via `Trans`.
    Method { method_item: HirItemId, name: Name },
}

impl Drop for CalcRel {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            CalcRel::Method { method_item: _, name } => { let _ = name; }
            CalcRel::Op(_) => {}
        }
    }
}

/// Single step in a `calc { start; rel rhs [by J]; .. }` chain.
pub struct HirCalcStep {
    pub rel: CalcRel,
    pub rhs: HirExprId,
    pub by_step: Option<HirByStep>,
    pub span: SourceSpan,
}

impl Drop for HirCalcStep {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirCalcStep { rel, rhs: _, by_step, span: _ } = self;
        let _ = (rel, by_step);
    }
}

/// Arm in `handle e with { E::op(pats) => body }`.
pub struct HirHandleArm {
    pub effect_id: HirItemId,
    pub op_index: usize,
    pub op_class: EffectClass,
    pub op_never_resumes: bool,
    pub param_pats: Vec<HirPatId>,
    pub body: HirExprId,
    pub span: SourceSpan,
}

impl Drop for HirHandleArm {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirHandleArm {
            effect_id: _,
            op_index: _,
            op_class: _,
            op_never_resumes: _,
            param_pats,
            body: _,
            span: _,
        } = self;
        let _ = param_pats;
    }
}

/// Arm in `match scrutinee { pat [if guard] => body }`.
pub struct HirMatchArm {
    pub pat: HirPatId,
    pub guard: Option<HirExprId>,
    pub body: HirExprId,
    pub span: SourceSpan,
}

/// Arm in `induction x using P { case(binders) => body }`.
pub struct HirInductArm {
    pub case_name: Name,
    pub binders: Vec<HirLocalId>,
    pub body: HirExprId,
    pub span: SourceSpan,
}

impl Drop for HirInductArm {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirInductArm { case_name, binders, body: _, span: _ } = self;
        let _ = (case_name, binders);
    }
}

/// Quantifier binder (`pat in dom` bounded or `pat: Ty` typed).
pub enum HirQuantBinder {
    /// Bounded finite `IntoIter` binder `pat in domain` (`bool` when body is `bool`).
    Bounded {
        pat: HirPatId,
        domain: HirExprId,
        /// False when `domain` is an infinite range `a..` (refused by `check8`).
        domain_is_finite: bool,
    },
    /// Unbounded typed binder `pat: Ty` (`Prop`, ghost only).
    Typed {
        pat: HirPatId,
        ty: HirTyId,
    },
}

/// Syntactic category of a `quote` expression.
pub enum HirQuoteKind {
    Items,
    Expr,
    Type,
    Arm,
    Pat,
}

impl Copy for HirQuoteKind {
    open(pub) fn copy(&self) -> (r: HirQuoteKind) ensures r == *self {
        match self {
            HirQuoteKind::Items => HirQuoteKind::Items,
            HirQuoteKind::Expr => HirQuoteKind::Expr,
            HirQuoteKind::Type => HirQuoteKind::Type,
            HirQuoteKind::Arm => HirQuoteKind::Arm,
            HirQuoteKind::Pat => HirQuoteKind::Pat,
        }
    }
}
impl Clone for HirQuoteKind { open(pub) fn clone(&self) -> (c: HirQuoteKind) ensures c == *self { self.copy() } }
impl Eq for HirQuoteKind {
    open(pub) fn eq(&self, other: &HirQuoteKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (HirQuoteKind::Items, HirQuoteKind::Items)
            | (HirQuoteKind::Expr, HirQuoteKind::Expr)
            | (HirQuoteKind::Type, HirQuoteKind::Type)
            | (HirQuoteKind::Arm, HirQuoteKind::Arm)
            | (HirQuoteKind::Pat, HirQuoteKind::Pat) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([HirQuoteKind::eq]);
}

/// Resolved pattern node in `HirArena.pats`.
pub enum HirPatKind {
    Wild,
    Binding { local: HirLocalId, is_mut: bool, is_ghost: bool, subpat: Option<HirPatId> },
    LitInt { value: i64, unsigned: bool },
    LitBool(bool),
    LitChar(char),
    /// Integer or `char` range `lo..hi` / `lo..=hi`; bounds are two's-complement bit patterns.
    Range { lo: Option<i64>, hi: Option<i64>, inclusive: bool, unsigned: bool },
    Tuple(Vec<HirPatId>),
    Struct { item: HirItemId, fields: Vec<(usize, HirPatId)>, has_rest: bool },
    Variant { item: HirItemId, variant: HirVariantId, fields: Vec<HirPatId> },
    Slice { prefix: Vec<HirPatId>, rest: Option<HirPatId>, suffix: Vec<HirPatId> },
    Or(Vec<HirPatId>),
    Ref(HirPatId),
    Error,
}

impl Drop for HirPatKind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirPatKind::Tuple(ps) | HirPatKind::Or(ps) => { let _ = ps; }
            HirPatKind::Struct { item: _, fields, has_rest: _ } => { let _ = fields; }
            HirPatKind::Variant { item: _, variant: _, fields } => { let _ = fields; }
            HirPatKind::Slice { prefix, rest: _, suffix } => { let _ = (prefix, suffix); }
            _ => {}
        }
    }
}

/// Field index of a field access on a value whose struct type is not known: its position in the
/// layout is unknown, so Core0 models it as an uninterpreted projection by name.
pub const FIELD_UNRESOLVED: usize = 0xffff_ffff_ffff_ffffusize;

/// Length of an array type whose length is a generic (or otherwise unevaluated) constant.
pub const ARRAY_LEN_UNKNOWN: u64 = 0xffff_ffff_ffff_ffffu64;

/// A surface construct that `lower_hir` cannot lower faithfully.  `lower_hir` puts an `Error`
/// node in its place and Core0 elaboration reports every entry as a hard error, so nothing is
/// guessed on the proving path.
pub struct HirUnsupported {
    /// Found in the body of a `ghost fn` or `law` item: Core0 elaboration does not use those
    /// bodies (the kernel model elaborates them from the AST), ghost translation does.
    pub ghost_item: bool,
    /// Source location of the construct.
    pub span: SourceSpan,
    /// What could not be lowered.
    pub msg: String,
}

impl Drop for HirUnsupported {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirUnsupported { span: _, msg } = self;
        let _ = msg;
    }
}

/// Typed pattern stored in `HirArena.pats`.
pub struct HirPat {
    pub id: HirPatId,
    pub kind: HirPatKind,
    pub ty: HirTyId,
    pub mode: HirMode,
    pub is_refutable: bool,
    pub span: SourceSpan,
}

impl Drop for HirPat {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirPat { id: _, kind, ty: _, mode: _, is_refutable: _, span: _ } = self;
        let _ = kind;
    }
}

/// Typed expression kind stored in `HirArena.exprs`.
pub enum HirExprKind {
    LitInt { value: i64, unsigned: bool, suffixed: bool },
    LitBool(bool),
    LitChar(char),
    LitStr(String),
    Local(HirLocalId),
    /// `old(p)` on `&mut` parameter `p`.
    Old(HirLocalId),
    /// Path reference to a resolved item (`fn`, `const`, `law`, unit `struct`/variant).
    ItemRef { item: HirItemId, ty_args: Vec<HirTyId> },
    /// Direct function, method, or law call (with per-argument `ghost` crossing markers).
    Call {
        callee: HirItemId,
        ty_args: Vec<HirTyId>,
        args: Vec<(HirExprId, bool)>,
        /// True when a `ghost &mut t[i]` `TokenIndex` argument appears.
        has_token_index_arg: bool,
    },
    /// Effect operation perform `E::op(args)`.
    Perform {
        effect_id: HirItemId,
        ty_args: Vec<HirTyId>,
        op_index: usize,
        args: Vec<(HirExprId, bool)>,
    },
    /// Indirect call to a closure or `ghost fn` value (or `h(v1, .., vn)` `∀`-elimination).
    CallValue {
        callee_expr: HirExprId,
        args: Vec<(HirExprId, bool)>,
    },
    /// Postfix `?` expression.
    TryOp {
        expr: HirExprId,
        lower: TryLowerKind,
    },
    Binary {
        op: HirBinOp,
        lhs: HirExprId,
        rhs: HirExprId,
        /// Optional surface tag for exec operators.
        surf_tag: Option<SurfTag>,
    },
    Unary {
        op: HirUnOp,
        operand: HirExprId,
        surf_tag: Option<SurfTag>,
    },
    /// Assignment `lhs = rhs` or compound assignment.
    Assign {
        lhs: HirExprId,
        rhs: HirExprId,
        compound: Option<HirBinOp>,
    },
    /// Explicit `as` cast (`lossless == true` on machine types; `e as Nat` carries `0 <= e`).
    Cast {
        expr: HirExprId,
        target: HirTyId,
        lossless: bool,
    },
    /// Target-first checked narrowing `T::narrow(e)`.
    Narrow {
        expr: HirExprId,
        target: HirTyId,
    },
    /// Indexing `base[index]`.
    Index {
        base: HirExprId,
        index: HirExprId,
    },
    /// Slicing `base[lo..hi]`.
    Slice {
        base: HirExprId,
        lo: Option<HirExprId>,
        hi: Option<HirExprId>,
        inclusive: bool,
    },
    /// Field or tuple projection `base.field`.
    Field {
        base: HirExprId,
        field_index: usize,
        field_name: Option<Name>,
        field_is_ghost: bool,
    },
    StructLit {
        item: HirItemId,
        fields: Vec<(usize, HirExprId)>,
    },
    TupleLit(Vec<HirExprId>),
    ArrayLit(Vec<HirExprId>),
    Repeat {
        elem: HirExprId,
        count: u64,
    },
    Block {
        stmts: Vec<HirStmtId>,
        tail: Option<HirExprId>,
    },
    If {
        cond: HirExprId,
        then_branch: HirExprId,
        else_branch: Option<HirExprId>,
    },
    Match {
        scrutinee: HirExprId,
        arms: Vec<HirMatchArm>,
    },
    Loop {
        loop_id: HirLoopId,
        label: Option<Name>,
        invariants: Vec<HirClauseId>,
        decreases: Option<HirClauseId>,
        body: HirExprId,
    },
    While {
        loop_id: HirLoopId,
        label: Option<Name>,
        cond: HirExprId,
        invariants: Vec<HirClauseId>,
        decreases: Option<HirClauseId>,
        body: HirExprId,
    },
    For {
        loop_id: HirLoopId,
        label: Option<Name>,
        pat: HirPatId,
        iter_expr: HirExprId,
        invariants: Vec<HirClauseId>,
        decreases: Option<HirClauseId>,
        body: HirExprId,
    },
    /// `handle scrutinee [invariant ..] with { arms }` (allowed in exec and ghost code).
    Handle {
        scrutinee: HirExprId,
        invariants: Vec<HirClauseId>,
        arms: Vec<HirHandleArm>,
        handled_effects: Vec<HirItemId>,
        captured_locals: Vec<HirLocalId>,
        is_ghost: bool,
    },
    /// `resume v` or bare `resume` (`value == Option::None` for `()`).
    Resume {
        value: Option<HirExprId>,
    },
    Return {
        value: Option<HirExprId>,
    },
    Break {
        target: Option<HirLoopId>,
        value: Option<HirExprId>,
    },
    Continue {
        target: Option<HirLoopId>,
    },
    Closure {
        body: HirBodyId,
        is_move: bool,
        written_ret: Option<HirTyId>,
        row: HirRowId,
        clauses: Vec<HirClauseId>,
    },
    /// `forall B, .. { body }` or `exists B, .. { body }`.
    Quant {
        is_forall: bool,
        binders: Vec<HirQuantBinder>,
        body: HirExprId,
        is_bounded: bool,
    },
    /// `call returns expected` (the syntax rules: `bool` for `trap`-only, `Prop` for `div`).
    Returns {
        call: HirExprId,
        expected: HirExprId,
        is_prop: bool,
    },
    /// `calc { start; rel rhs [by J]; .. }`.
    Calc {
        start: HirExprId,
        steps: Vec<HirCalcStep>,
    },
    /// `induction target_param using principle { arms }`.
    Induction {
        target_param: HirLocalId,
        principle: HirItemId,
        arms: Vec<HirInductArm>,
    },
    /// Checking-mode `by J` proof expression.
    ByExpr(HirByStep),
    /// Explicit `ghost { .. }` or `ghost e` crossing block inside exec code.
    GhostBlock(HirExprId),
    /// `quote { .. }` / `quote expr(..)` / `quote type(..)` / `quote arm(..)` / `quote pat(..)`.
    Quote {
        kind: HirQuoteKind,
        template_id: u32,
        splices: Vec<HirExprId>,
    },
    /// Explicit `trap(kind)` call.
    Trap(TrapKind),
    /// Checked `unreachable()` site (empty row, obligation `false`).
    Unreachable,
    /// Unfinished skeleton hole `todo` (empty row, `<scope>.todo` debt).
    Todo,
    /// Error recovery sentinel.
    Error,
}

impl Drop for HirExprKind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirExprKind::LitStr(s) => { let _ = s; }
            HirExprKind::ItemRef { item: _, ty_args } => { let _ = ty_args; }
            HirExprKind::Call { callee: _, ty_args, args, has_token_index_arg: _ } => { let _ = (ty_args, args); }
            HirExprKind::Perform { effect_id: _, ty_args, op_index: _, args } => { let _ = (ty_args, args); }
            HirExprKind::CallValue { callee_expr: _, args } => { let _ = args; }
            HirExprKind::Field { base: _, field_index: _, field_name, field_is_ghost: _ } => { let _ = field_name; }
            HirExprKind::StructLit { item: _, fields } => { let _ = fields; }
            HirExprKind::TupleLit(es) | HirExprKind::ArrayLit(es) => { let _ = es; }
            HirExprKind::Block { stmts, tail: _ } => { let _ = stmts; }
            HirExprKind::Match { scrutinee: _, arms } => { let _ = arms; }
            HirExprKind::Loop { loop_id: _, label, invariants, decreases: _, body: _ } => {
                let _ = (label, invariants);
            }
            HirExprKind::While { loop_id: _, label, cond: _, invariants, decreases: _, body: _ } => {
                let _ = (label, invariants);
            }
            HirExprKind::For { loop_id: _, label, pat: _, iter_expr: _, invariants, decreases: _, body: _ } => {
                let _ = (label, invariants);
            }
            HirExprKind::Handle {
                scrutinee: _,
                invariants,
                arms,
                handled_effects,
                captured_locals,
                is_ghost: _,
            } => {
                let _ = (invariants, arms, handled_effects, captured_locals);
            }
            HirExprKind::Closure { body: _, is_move: _, written_ret: _, row: _, clauses } => { let _ = clauses; }
            HirExprKind::Quant { is_forall: _, binders, body: _, is_bounded: _ } => { let _ = binders; }
            HirExprKind::Calc { start: _, steps } => { let _ = steps; }
            HirExprKind::Induction { target_param: _, principle: _, arms } => { let _ = arms; }
            HirExprKind::ByExpr(step) => { let _ = step; }
            HirExprKind::Quote { kind: _, template_id: _, splices } => { let _ = splices; }
            _ => {}
        }
    }
}

/// Typed expression node stored in `HirArena.exprs`.
pub struct HirExpr {
    pub id: HirExprId,
    pub kind: HirExprKind,
    pub ty: HirTyId,
    pub mode: HirMode,
    pub hygiene: HirHygieneMark,
    pub span: SourceSpan,
}

impl Drop for HirExpr {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirExpr { id: _, kind, ty: _, mode: _, hygiene: _, span: _ } = self;
        let _ = kind;
    }
}

/// Typed statement kind stored in `HirArena.stmts`.
pub enum HirStmtKind {
    Let {
        pat: HirPatId,
        ascribed_ty: Option<HirTyId>,
        init: HirExprId,
        is_ghost: bool,
        is_mut: bool,
        else_block: Option<HirExprId>,
    },
    Assert {
        label: Option<Name>,
        prop: HirExprId,
        by_step: Option<HirByStep>,
    },
    GhostStmt(HirExprId),
    Defer(HirExprId),
    Expr {
        expr: HirExprId,
        has_semi: bool,
    },
    LocalItem(HirItemId),
}

impl Drop for HirStmtKind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirStmtKind::Assert { label, prop: _, by_step } => { let _ = (label, by_step); }
            _ => {}
        }
    }
}

/// Typed statement node stored in `HirArena.stmts`.
pub struct HirStmt {
    pub id: HirStmtId,
    pub kind: HirStmtKind,
    pub mode: HirMode,
    pub span: SourceSpan,
}

impl Drop for HirStmt {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirStmt { id: _, kind, mode: _, span: _ } = self;
        let _ = kind;
    }
}

// ---- Attributes, Locals, Generics, Items, and Bodies ------------------------------------------------

/// Closed set of 11 built-in attributes.
pub enum BuiltinAttrKind {
    Prim,
    Kernel,
    ExtOp,
    Lang,
    Ffi,
    Syscall,
    Dict,
    Tactic,
    Attribute,
    Cfg,
    Target,
}

impl BuiltinAttrKind {
    /// Whether an item-comptime expander is forbidden from emitting this built-in attribute
    /// (`error[expansion-binds]`).
    pub open(pub) fn is_forbidden_in_expansion(self) -> (forbid: bool)
        ensures forbid <==> (match self {
            BuiltinAttrKind::Prim
            | BuiltinAttrKind::Kernel
            | BuiltinAttrKind::ExtOp
            | BuiltinAttrKind::Lang
            | BuiltinAttrKind::Ffi
            | BuiltinAttrKind::Syscall
            | BuiltinAttrKind::Target
            | BuiltinAttrKind::Attribute => true,
            BuiltinAttrKind::Dict | BuiltinAttrKind::Tactic | BuiltinAttrKind::Cfg => false,
        })
    {
        match self {
            BuiltinAttrKind::Prim
            | BuiltinAttrKind::Kernel
            | BuiltinAttrKind::ExtOp
            | BuiltinAttrKind::Lang
            | BuiltinAttrKind::Ffi
            | BuiltinAttrKind::Syscall
            | BuiltinAttrKind::Target
            | BuiltinAttrKind::Attribute => true,
            BuiltinAttrKind::Dict | BuiltinAttrKind::Tactic | BuiltinAttrKind::Cfg => false,
        }
    }
}

impl Copy for BuiltinAttrKind {
    open(pub) fn copy(&self) -> (r: BuiltinAttrKind) ensures r == *self {
        match self {
            BuiltinAttrKind::Prim => BuiltinAttrKind::Prim,
            BuiltinAttrKind::Kernel => BuiltinAttrKind::Kernel,
            BuiltinAttrKind::ExtOp => BuiltinAttrKind::ExtOp,
            BuiltinAttrKind::Lang => BuiltinAttrKind::Lang,
            BuiltinAttrKind::Ffi => BuiltinAttrKind::Ffi,
            BuiltinAttrKind::Syscall => BuiltinAttrKind::Syscall,
            BuiltinAttrKind::Dict => BuiltinAttrKind::Dict,
            BuiltinAttrKind::Tactic => BuiltinAttrKind::Tactic,
            BuiltinAttrKind::Attribute => BuiltinAttrKind::Attribute,
            BuiltinAttrKind::Cfg => BuiltinAttrKind::Cfg,
            BuiltinAttrKind::Target => BuiltinAttrKind::Target,
        }
    }
}
impl Clone for BuiltinAttrKind { open(pub) fn clone(&self) -> (c: BuiltinAttrKind) ensures c == *self { self.copy() } }
impl Eq for BuiltinAttrKind {
    open(pub) fn eq(&self, other: &BuiltinAttrKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (BuiltinAttrKind::Prim, BuiltinAttrKind::Prim)
            | (BuiltinAttrKind::Kernel, BuiltinAttrKind::Kernel)
            | (BuiltinAttrKind::ExtOp, BuiltinAttrKind::ExtOp)
            | (BuiltinAttrKind::Lang, BuiltinAttrKind::Lang)
            | (BuiltinAttrKind::Ffi, BuiltinAttrKind::Ffi)
            | (BuiltinAttrKind::Syscall, BuiltinAttrKind::Syscall)
            | (BuiltinAttrKind::Dict, BuiltinAttrKind::Dict)
            | (BuiltinAttrKind::Tactic, BuiltinAttrKind::Tactic)
            | (BuiltinAttrKind::Attribute, BuiltinAttrKind::Attribute)
            | (BuiltinAttrKind::Cfg, BuiltinAttrKind::Cfg)
            | (BuiltinAttrKind::Target, BuiltinAttrKind::Target) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([BuiltinAttrKind::eq]);
}

/// Expansion capability flags declared in `#[attribute(name, adds(..))]`.
pub struct AddsMask {
    /// Permits emitting `impl` items (including inherent ghost `impl` blocks on `effect E`, never `impl Drop`).
    pub impls: bool,
    /// Permits emitting `law` items.
    pub laws: bool,
    /// Permits emitting `const` and `ghost const` items.
    pub consts: bool,
    /// Permits emitting general top-level items (still subject to `error[expansion-binds]` and `error[expansion-drop]`).
    pub items: bool,
    /// Explicitly permits emitting `impl Drop` (`error[expansion-drop]` when false).
    pub drop_impl: bool,
}

impl AddsMask {
    /// Empty mask permitting no emitted items (inert `Attribute`).
    pub const NONE: AddsMask = AddsMask { impls: false, laws: false, consts: false, items: false, drop_impl: false };
    /// `adds(impls)` mask used by `#[attribute(derive, adds(impls))]`.
    pub const IMPLS: AddsMask = AddsMask { impls: true, laws: false, consts: false, items: false, drop_impl: false };
    /// `adds(consts, laws)` mask used by `#[attribute(rule, adds(consts, laws))]`.
    pub const CONSTS_LAWS: AddsMask = AddsMask { impls: false, laws: true, consts: true, items: false, drop_impl: false };
    /// Default mask for item-level `comptime f(args);` (`adds(items)` without `Drop`).
    pub const ITEMS: AddsMask = AddsMask { impls: true, laws: true, consts: true, items: true, drop_impl: false };
}

impl Copy for AddsMask {
    open(pub) fn copy(&self) -> (r: AddsMask) ensures r == *self {
        AddsMask {
            impls: self.impls,
            laws: self.laws,
            consts: self.consts,
            items: self.items,
            drop_impl: self.drop_impl,
        }
    }
}
impl Clone for AddsMask { open(pub) fn clone(&self) -> (c: AddsMask) ensures c == *self { self.copy() } }
impl Eq for AddsMask {
    open(pub) fn eq(&self, other: &AddsMask) -> (b: bool) ensures b <==> (*self == *other) {
        self.impls == other.impls
            && self.laws == other.laws
            && self.consts == other.consts
            && self.items == other.items
            && self.drop_impl == other.drop_impl
    }
    law eq_spec(a, b) by crush([AddsMask::eq]);
}

/// Resolved outer or inner attribute attached to an HIR item.
pub enum HirAttrKind {
    Builtin { kind: BuiltinAttrKind, key: Option<String>, adds: AddsMask },
    Library { attr_item: HirItemId, args: Vec<HirExprId> },
}

impl Drop for HirAttrKind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirAttrKind::Builtin { kind: _, key, adds: _ } => { let _ = key; }
            HirAttrKind::Library { attr_item: _, args } => { let _ = args; }
        }
    }
}

/// Attribute record stored in `HirArena.attrs`.
pub struct HirAttr {
    pub id: HirAttrId,
    pub kind: HirAttrKind,
    pub is_inner: bool,
    pub span: SourceSpan,
}

impl Drop for HirAttr {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirAttr { id: _, kind, is_inner: _, span: _ } = self;
        let _ = kind;
    }
}

/// Generic parameter kind (`T: Bounds`, `const N: Ty`, or `effect E`).
pub enum HirGenericKind {
    Type {
        /// True when `T: Sized` holds (default true unless `?Sized` is written).
        is_sized: bool,
        /// True when `T: Discard` holds (default true unless `?Discard` is written).
        is_discard: bool,
        trait_bounds: Vec<HirItemId>,
    },
    Const { ty: HirTyId },
    Effect,
}

impl Drop for HirGenericKind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirGenericKind::Type { is_sized: _, is_discard: _, trait_bounds } => { let _ = trait_bounds; }
            HirGenericKind::Const { ty: _ } | HirGenericKind::Effect => {}
        }
    }
}

/// Generic parameter record stored in `HirArena.generics`.
pub struct HirGenericParam {
    pub id: HirGenericId,
    pub name: Name,
    pub kind: HirGenericKind,
    pub span: SourceSpan,
}

impl Drop for HirGenericParam {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirGenericParam { id: _, name, kind, span: _ } = self;
        let _ = (name, kind);
    }
}

/// Local parameter, result binder, `let` binding, or hypothesis stored in `HirArena.locals`.
pub struct HirLocal {
    pub id: HirLocalId,
    pub name: Name,
    pub ty: HirTyId,
    pub mode: HirMode,
    pub linearity: Linearity,
    pub is_mut: bool,
    pub is_param: bool,
    /// True for contract-only result binders `-> (m: T)` (`error[result-in-body]` if named in body).
    pub is_result_binder: bool,
    pub hygiene: HirHygieneMark,
    pub span: SourceSpan,
}

impl Drop for HirLocal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirLocal {
            id: _,
            name,
            ty: _,
            mode: _,
            linearity: _,
            is_mut: _,
            is_param: _,
            is_result_binder: _,
            hygiene: _,
            span: _,
        } = self;
        let _ = name;
    }
}

/// Struct or enum-variant field record in `HirArena.fields`.
pub struct HirField {
    pub id: HirFieldId,
    pub name: Option<Name>,
    pub index: usize,
    pub ty: HirTyId,
    pub vis: Visibility,
    pub mode: HirMode,
    pub linearity: Linearity,
    pub span: SourceSpan,
}

impl Drop for HirField {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirField { id: _, name, index: _, ty: _, vis: _, mode: _, linearity: _, span: _ } = self;
        let _ = name;
    }
}

/// Enum variant record in `HirArena.variants`.
pub struct HirVariant {
    pub id: HirVariantId,
    pub name: Name,
    pub fields: Vec<HirFieldId>,
    pub span: SourceSpan,
}

impl Drop for HirVariant {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirVariant { id: _, name, fields, span: _ } = self;
        let _ = (name, fields);
    }
}

/// Operation declared inside an `effect E { .. }` item.
pub struct HirEffectOp {
    pub name: Name,
    pub class: EffectClass,
    pub params: Vec<HirLocalId>,
    pub ret_ty: HirTyId,
    /// Count of written generic parameters on this operation (must be `0`, else `error[generic-effect-op]`).
    pub written_generic_count: usize,
    pub clauses: Vec<HirClauseId>,
    pub span: SourceSpan,
}

impl Drop for HirEffectOp {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirEffectOp {
            name,
            class: _,
            params,
            ret_ty: _,
            written_generic_count: _,
            clauses,
            span: _,
        } = self;
        let _ = (name, params, clauses);
    }
}

/// Named or unnamed part of a function's return tuple (`-> (r: T, ghost g: G)`).
pub struct HirRetPart {
    pub binder: Option<HirLocalId>,
    pub ty: HirTyId,
    pub mode: HirMode,
}

impl Copy for HirRetPart {
    open(pub) fn copy(&self) -> (r: HirRetPart) ensures r == *self {
        HirRetPart { binder: self.binder.copy(), ty: self.ty, mode: self.mode }
    }
}
impl Clone for HirRetPart { open(pub) fn clone(&self) -> (c: HirRetPart) ensures c == *self { self.copy() } }

/// Executable or ghost body stored in `HirArena.bodies`.
pub struct HirBody {
    pub id: HirBodyId,
    pub owner: HirItemId,
    pub params: Vec<HirLocalId>,
    pub root: HirExprId,
    pub mode: HirMode,
    pub span: SourceSpan,
}

impl Drop for HirBody {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirBody { id: _, owner: _, params, root: _, mode: _, span: _ } = self;
        let _ = params;
    }
}

/// Top-level or associated HIR item kind.
pub enum HirItemKind {
    Mod {
        mod_id: HirModId,
        items: Vec<HirItemId>,
    },
    Struct {
        fields: Vec<HirFieldId>,
        invariants: Vec<HirClauseId>,
        is_ghost: bool,
        is_linear: bool,
        /// True iff every field is module-private (required whenever `invariants` is non-empty;
        /// any `pub` or `pub(crate)` field emits `error[invariant-pub-field]`).
        all_fields_private: bool,
    },
    Enum {
        variants: Vec<HirVariantId>,
        is_ghost: bool,
        is_linear: bool,
    },
    Effect {
        ops: Vec<HirEffectOp>,
        ghost_helpers: Vec<HirItemId>,
    },
    Trait {
        is_ghost: bool,
        members: Vec<HirItemId>,
        assoc_effects: Vec<Name>,
    },
    Impl {
        trait_item: Option<HirItemId>,
        self_ty: HirTyId,
        /// True when this is an inherent `impl<..> E<..>` on an `effect E`.
        is_effect_impl: bool,
        /// True when this is `impl Drop for ..` (requires `adds(Drop)` in expanders).
        is_drop_impl: bool,
        /// Optional associated `effect E = Row;` binding (omitted defaults to `()`).
        assoc_effect_bindings: Vec<(Name, HirRowId)>,
        members: Vec<HirItemId>,
    },
    Fn {
        mode: HirMode,
        is_asm: bool,
        open_scope: OpenScope,
        /// True when the surface explicitly wrote bare `open` on a `ghost fn` (refused by `check8`).
        had_bare_open_on_ghost: bool,
        /// True when declared locally inside a block (never allowed to carry `open`).
        is_local: bool,
        params: Vec<HirLocalId>,
        ret_parts: Vec<HirRetPart>,
        /// Full return type (exec + ghost tuple, or single `ret_parts[0].ty`).
        ret_ty: HirTyId,
        /// Exec-only return type used to resolve `?`.
        exec_ret_ty: HirTyId,
        row: HirRowId,
        clauses: Vec<HirClauseId>,
        body: Option<HirBodyId>,
        /// Owning trait `impl` item when this function is a trait-impl member.
        parent_impl: Option<HirItemId>,
    },
    Law {
        params: Vec<HirLocalId>,
        row: HirRowId,
        clauses: Vec<HirClauseId>,
        body: Option<HirBodyId>,
        is_trait_member: bool,
        is_kernel_bound: bool,
        /// Populated by `check8` when any hint cites `f::body`.
        body_dep_targets: Vec<HirItemId>,
    },
    Const {
        mode: HirMode,
        ty: HirTyId,
        body: Option<HirBodyId>,
    },
    TypeAlias {
        mode: HirMode,
        is_linear: bool,
        rhs: Option<HirTyId>,
    },
    EffectAlias {
        rhs: HirRowId,
    },
    ComptimeCall {
        callee: HirItemId,
        args: Vec<HirExprId>,
    },
}

impl Drop for HirItemKind {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            HirItemKind::Mod { mod_id: _, items } => { let _ = items; }
            HirItemKind::Struct { fields, invariants, is_ghost: _, is_linear: _, all_fields_private: _ } => {
                let _ = (fields, invariants);
            }
            HirItemKind::Enum { variants, is_ghost: _, is_linear: _ } => { let _ = variants; }
            HirItemKind::Effect { ops, ghost_helpers } => { let _ = (ops, ghost_helpers); }
            HirItemKind::Trait { is_ghost: _, members, assoc_effects } => { let _ = (members, assoc_effects); }
            HirItemKind::Impl {
                trait_item: _,
                self_ty: _,
                is_effect_impl: _,
                is_drop_impl: _,
                assoc_effect_bindings,
                members,
            } => {
                let _ = (assoc_effect_bindings, members);
            }
            HirItemKind::Fn {
                mode: _,
                is_asm: _,
                open_scope: _,
                had_bare_open_on_ghost: _,
                is_local: _,
                params,
                ret_parts,
                ret_ty: _,
                exec_ret_ty: _,
                row: _,
                clauses,
                body: _,
                parent_impl: _,
            } => {
                let _ = (params, ret_parts, clauses);
            }
            HirItemKind::Law {
                params,
                row: _,
                clauses,
                body: _,
                is_trait_member: _,
                is_kernel_bound: _,
                body_dep_targets,
            } => {
                let _ = (params, clauses, body_dep_targets);
            }
            HirItemKind::ComptimeCall { callee: _, args } => { let _ = args; }
            HirItemKind::Const { .. }
            | HirItemKind::TypeAlias { .. }
            | HirItemKind::EffectAlias { .. } => {}
        }
    }
}

/// Complete resolved and typed HIR item stored in `HirArena.items`.
pub struct HirItem {
    pub id: HirItemId,
    pub parent_mod: HirModId,
    pub name: Name,
    pub vis: Visibility,
    pub generics: Vec<HirGenericId>,
    pub attrs: Vec<HirAttrId>,
    pub kind: HirItemKind,
    /// Hygiene scope that produced this item (`HirHygieneMark::ROOT` for hand-written source).
    pub origin_hygiene: HirHygieneMark,
    pub span: SourceSpan,
}

impl Drop for HirItem {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirItem {
            id: _,
            parent_mod: _,
            name,
            vis: _,
            generics,
            attrs,
            kind,
            origin_hygiene: _,
            span: _,
        } = self;
        let _ = (name, generics, attrs, kind);
    }
}

// ---- Canonical Front-End Diagnostic Codes -----------------------------------------------------------

/// Machine-readable diagnostic codes emitted by the Tactile front end and expander.
pub enum FrontDiagCode {
    MacroCall,
    GenericEffectOp,
    TryGhostResult,
    TryOpenClosure,
    TryResidualMismatch,
    CalcStep,
    ExpansionBinds,
    ExpansionDrop,
    ClauseOrder,
    ClauseMissingExpr,
    ImplRequires,
    InvariantPubField,
    LabelShadows,
    StaleLabel,
    UndeclaredDiv,
    ResultInBody,
    OpenGhostFn,
    AmbiguousHint,
    PrivateInPublic,
    RowOutgrowsBoundary,
    TailResumptiveExit,
    NonTailResume,
    RowVarPartial,
    GhostInExec,
    ExecMoveBeforeGhost,
    PureGhostDiscarded,
    NonDecidableSplit,
    DivCallWithoutReturns,
    SpecWfFailed,
    MissingLawProof,
    InvalidStructInvariant,
    ClosedBodyUnfold,
    CostLine,
    ExpansionAddsViolation,
    InvalidOldParam,
}

impl FrontDiagCode {
    /// Canonical kebab-case diagnostic code string printed as `error[<code>]`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            FrontDiagCode::MacroCall => "macro-call",
            FrontDiagCode::GenericEffectOp => "generic-effect-op",
            FrontDiagCode::TryGhostResult => "try-ghost-result",
            FrontDiagCode::TryOpenClosure => "try-open-closure",
            FrontDiagCode::TryResidualMismatch => "try-residual-mismatch",
            FrontDiagCode::CalcStep => "calc-step",
            FrontDiagCode::ExpansionBinds => "expansion-binds",
            FrontDiagCode::ExpansionDrop => "expansion-drop",
            FrontDiagCode::ClauseOrder => "clause-order",
            FrontDiagCode::ClauseMissingExpr => "clause-missing-expr",
            FrontDiagCode::ImplRequires => "impl-requires",
            FrontDiagCode::InvariantPubField => "invariant-pub-field",
            FrontDiagCode::LabelShadows => "label-shadows",
            FrontDiagCode::StaleLabel => "stale-label",
            FrontDiagCode::UndeclaredDiv => "undeclared-div",
            FrontDiagCode::ResultInBody => "result-in-body",
            FrontDiagCode::OpenGhostFn => "open-ghost-fn",
            FrontDiagCode::AmbiguousHint => "ambiguous-hint",
            FrontDiagCode::PrivateInPublic => "private-in-public",
            FrontDiagCode::RowOutgrowsBoundary => "row-outgrows-boundary",
            FrontDiagCode::TailResumptiveExit => "tail-resumptive-exit",
            FrontDiagCode::NonTailResume => "non-tail-resume",
            FrontDiagCode::RowVarPartial => "row-var-partial",
            FrontDiagCode::GhostInExec => "ghost-in-exec",
            FrontDiagCode::ExecMoveBeforeGhost => "exec-move-before-ghost",
            FrontDiagCode::PureGhostDiscarded => "pure-ghost-discarded",
            FrontDiagCode::NonDecidableSplit => "non-decidable-split",
            FrontDiagCode::DivCallWithoutReturns => "div-call-without-returns",
            FrontDiagCode::SpecWfFailed => "spec-wf-failed",
            FrontDiagCode::MissingLawProof => "missing-law-proof",
            FrontDiagCode::InvalidStructInvariant => "invalid-struct-invariant",
            FrontDiagCode::ClosedBodyUnfold => "closed-body-unfold",
            FrontDiagCode::CostLine => "cost-line",
            FrontDiagCode::ExpansionAddsViolation => "expansion-adds-violation",
            FrontDiagCode::InvalidOldParam => "invalid-old-param",
        }
    }
}

impl Copy for FrontDiagCode {
    open(pub) fn copy(&self) -> (r: FrontDiagCode) ensures r == *self {
        match self {
            FrontDiagCode::MacroCall => FrontDiagCode::MacroCall,
            FrontDiagCode::GenericEffectOp => FrontDiagCode::GenericEffectOp,
            FrontDiagCode::TryGhostResult => FrontDiagCode::TryGhostResult,
            FrontDiagCode::TryOpenClosure => FrontDiagCode::TryOpenClosure,
            FrontDiagCode::TryResidualMismatch => FrontDiagCode::TryResidualMismatch,
            FrontDiagCode::CalcStep => FrontDiagCode::CalcStep,
            FrontDiagCode::ExpansionBinds => FrontDiagCode::ExpansionBinds,
            FrontDiagCode::ExpansionDrop => FrontDiagCode::ExpansionDrop,
            FrontDiagCode::ClauseOrder => FrontDiagCode::ClauseOrder,
            FrontDiagCode::ClauseMissingExpr => FrontDiagCode::ClauseMissingExpr,
            FrontDiagCode::ImplRequires => FrontDiagCode::ImplRequires,
            FrontDiagCode::InvariantPubField => FrontDiagCode::InvariantPubField,
            FrontDiagCode::LabelShadows => FrontDiagCode::LabelShadows,
            FrontDiagCode::StaleLabel => FrontDiagCode::StaleLabel,
            FrontDiagCode::UndeclaredDiv => FrontDiagCode::UndeclaredDiv,
            FrontDiagCode::ResultInBody => FrontDiagCode::ResultInBody,
            FrontDiagCode::OpenGhostFn => FrontDiagCode::OpenGhostFn,
            FrontDiagCode::AmbiguousHint => FrontDiagCode::AmbiguousHint,
            FrontDiagCode::PrivateInPublic => FrontDiagCode::PrivateInPublic,
            FrontDiagCode::RowOutgrowsBoundary => FrontDiagCode::RowOutgrowsBoundary,
            FrontDiagCode::TailResumptiveExit => FrontDiagCode::TailResumptiveExit,
            FrontDiagCode::NonTailResume => FrontDiagCode::NonTailResume,
            FrontDiagCode::RowVarPartial => FrontDiagCode::RowVarPartial,
            FrontDiagCode::GhostInExec => FrontDiagCode::GhostInExec,
            FrontDiagCode::ExecMoveBeforeGhost => FrontDiagCode::ExecMoveBeforeGhost,
            FrontDiagCode::PureGhostDiscarded => FrontDiagCode::PureGhostDiscarded,
            FrontDiagCode::NonDecidableSplit => FrontDiagCode::NonDecidableSplit,
            FrontDiagCode::DivCallWithoutReturns => FrontDiagCode::DivCallWithoutReturns,
            FrontDiagCode::SpecWfFailed => FrontDiagCode::SpecWfFailed,
            FrontDiagCode::MissingLawProof => FrontDiagCode::MissingLawProof,
            FrontDiagCode::InvalidStructInvariant => FrontDiagCode::InvalidStructInvariant,
            FrontDiagCode::ClosedBodyUnfold => FrontDiagCode::ClosedBodyUnfold,
            FrontDiagCode::CostLine => FrontDiagCode::CostLine,
            FrontDiagCode::ExpansionAddsViolation => FrontDiagCode::ExpansionAddsViolation,
            FrontDiagCode::InvalidOldParam => FrontDiagCode::InvalidOldParam,
        }
    }
}
impl Clone for FrontDiagCode { open(pub) fn clone(&self) -> (c: FrontDiagCode) ensures c == *self { self.copy() } }
impl Eq for FrontDiagCode {
    open(pub) fn eq(&self, other: &FrontDiagCode) -> (b: bool) ensures b <==> (*self == *other) {
        self.copy().as_str() == other.copy().as_str()
    }
    law eq_spec(a, b) by crush([FrontDiagCode::eq, FrontDiagCode::as_str]);
}

/// Builds a structured `Diagnostic` (`door::types::DoorDiag`) with canonical front-end code.
pub fn make_front_diag(
    code: FrontDiagCode,
    severity: DiagSeverity,
    message: &str,
    span: SourceSpan,
    help: Option<&str>,
) -> (d: Diagnostic) with Alloc
    ensures d.severity == severity
{
    let help_owned = match help {
        Option::Some(h) => Option::Some(String::from_str(h)),
        Option::None => Option::None,
    };
    Diagnostic {
        code: String::from_str(code.as_str()),
        severity,
        message: String::from_str(message),
        span: Option::Some(span),
        obligation: Option::None,
        help: help_owned,
    }
}

/// Convenience builder for an `Error`-severity front-end diagnostic.
pub fn make_front_error(
    code: FrontDiagCode,
    message: &str,
    span: SourceSpan,
    help: Option<&str>,
) -> (d: Diagnostic) with Alloc
    ensures d.severity == DiagSeverity::Error
{
    make_front_diag(code, DiagSeverity::Error, message, span, help)
}

/// Convenience builder for a `Warning`-severity front-end diagnostic.
pub fn make_front_warning(
    code: FrontDiagCode,
    message: &str,
    span: SourceSpan,
    help: Option<&str>,
) -> (d: Diagnostic) with Alloc
    ensures d.severity == DiagSeverity::Warning
{
    make_front_diag(code, DiagSeverity::Warning, message, span, help)
}

// ---- `HirArena` (Single Typed, Resolved Front-End Arena) --------------------------------------------

/// Module descriptor stored in `HirArena.mods`.
pub struct HirMod {
    pub id: HirModId,
    pub parent: Option<HirModId>,
    pub name: Name,
    pub vis: Visibility,
    pub items: Vec<HirItemId>,
    /// Modules opted into via `#![auto(..)]`.
    pub auto_rule_mods: Vec<HirModId>,
    pub span: SourceSpan,
}

impl Drop for HirMod {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirMod { id: _, parent: _, name, vis: _, items, auto_rule_mods, span: _ } = self;
        let _ = (name, items, auto_rule_mods);
    }
}

/// Single typed, resolved crate HIR arena.
pub struct HirArena {
    pub crate_name: String,
    pub crate_source_hash: Digest,
    pub items: Vec<HirItem>,
    pub mods: Vec<HirMod>,
    pub bodies: Vec<HirBody>,
    pub exprs: Vec<HirExpr>,
    pub stmts: Vec<HirStmt>,
    pub pats: Vec<HirPat>,
    pub types: Vec<HirType>,
    pub locals: Vec<HirLocal>,
    pub rows: Vec<HirEffectRow>,
    pub clauses: Vec<HirClause>,
    pub attrs: Vec<HirAttr>,
    pub fields: Vec<HirField>,
    pub variants: Vec<HirVariant>,
    pub generics: Vec<HirGenericParam>,
    pub loan_sets: Vec<LoanSet>,
    /// Inherent/trait impl self-type names recorded per method item (`__trait__` for trait impls).
    pub impl_self_names: Vec<(HirItemId, String)>,
    /// Trait `impl` methods by name, any of which a by-name call may reach.
    pub trait_impl_methods: Vec<(HirItemId, String)>,
    /// By-name calls that may dispatch to a trait `impl`: the call, the method name, whether the
    /// traits' rows for it include `div` / `trap`, and whether it is on a type parameter strictly
    /// inside the calling impl's `Self` (so a chain of such calls ends).
    pub dispatch_calls: Vec<(HirExprId, String, bool, bool, bool)>,
    /// Calls out of the unit with the trait `impl` methods of it that they may call back.
    pub external_dispatch: Vec<(HirExprId, HirItemId)>,
    /// By expression index, the other trait `impl` methods of the unit a call may reach: one out of
    /// the unit that is handed their types, or an operator on them. Only `div` and `trap` flow.
    pub callbacks: HashMap<u32, Vec<HirItemId>>,
    /// `impl` methods whose `Self` has a type parameter as a proper part.
    pub compound_self_methods: Vec<HirItemId>,
    /// Direct calls, in order, that pass on only type parameters a cycle through trait calls
    /// may (`lower_hir`'s `note_param_call`).
    pub param_calls: Vec<HirExprId>,
    /// Trait `impl` methods declaring `div` or `trap` that the trait method's row does not.
    pub row_overreach: Vec<HirItemId>,
    /// Those whose trait method's row is not known, so it cannot be compared.
    pub row_unseen: Vec<HirItemId>,
    /// Executable calls leaving these files whose callee declares effects, in call order.
    pub extern_effects: Vec<(HirExprId, Vec<EffectAtom>)>,
    /// By expression index, what the destructors of the values an expression may drop declare
    /// (`T::Drop`, from any file). The atoms of a by-value parameter are on its body's root.
    pub drop_effects: HashMap<u32, Vec<EffectAtom>>,
    /// Associated effect names no module declares as an effect.
    pub assoc_names: Vec<String>,
    /// Executable calls leaving these files whose callee's row is not known. `certifying` refuses
    /// them.
    pub unknown_callees: Vec<HirExprId>,
    /// Set by the driver when this check can end in `verdict=pass`, which refuses `row_unseen`.
    pub certifying: bool,
    /// Set by the driver on the crate being proven, which reports an `unknown_callees` call itself:
    /// it makes the verdict `unproved` rather than refusing the program.
    pub defer_unknown: bool,
    /// Closures passed to a function that handles these effects around every use of them.
    pub absorbed: Vec<(HirExprId, Vec<String>)>,
    /// Bodiless `ghost fn`s carrying `#[kernel("<lean>")]`, with the raw (unvalidated) Lean name
    /// (empty when the attribute has no string argument).
    pub kernel_items: Vec<(HirItemId, String)>,
    /// Bodiless `ghost fn`s carrying `#[kernel("<lean>", contract)]`: contracts mean the Lean
    /// constant itself, which the proof base must declare at the signature's model reading.
    pub lean_items: Vec<(HirItemId, String)>,
    /// Integer literals above `u64::MAX` (lowered as `0`; never translate them).
    pub oversized_lits: Vec<HirExprId>,
    /// Struct literals whose fields could not be placed in declaration order; never verify them.
    pub unplaced_lits: Vec<HirExprId>,
    /// Paths that resolved to nothing (an associated or generic constant, say), lowered as `0`.
    pub unresolved_paths: Vec<HirExprId>,
    /// Methods that share a `Type::name` lookup key, so that a use of one may reach another.
    pub ambiguous_methods: Vec<HirItemId>,
    /// Source lines of the contract clauses (other than `requires`) that no item keeps (trait
    /// members, local items, `asm fn`, effect operations, handlers), so nothing checks them.
    pub unchecked_contracts: Vec<u32>,
    /// Bodies that may owe an obligation and that no verifier reaches unless the specification path
    /// reports them checked: `(line, (file id << 32) | offset)`.
    pub unverified_bodies: Vec<(u32, u64)>,
    /// `#[kernel]` specs declared in a function body or trait, which never become items, as
    /// `(name, Lean name)`.
    pub unbound_kernel_specs: Vec<(String, String)>,
    /// Names under which a dependency crate's `#[kernel]` spec may be called: free paths (its other
    /// ghost functions included, as they may wrap one) and methods. Set by the driver.
    pub dep_spec_names: Vec<String>,
    pub dep_spec_methods: Vec<String>,
    /// Methods declared by the crates of the program's own (not `std` or `lang`). A spec must not
    /// read a call that may mean one of them as the `std` method of its name. Set by the driver.
    pub own_methods: Vec<String>,
    /// Resolved `main` item at crate root, if this crate is a binary.
    pub main_item: Option<HirItemId>,
    /// Constructs `lower_hir` refused to lower.
    pub unsupported: Vec<HirUnsupported>,
    /// Types given their own `eq` by a trait `impl`, which `==` calls.
    pub hand_eq_items: Vec<HirItemId>,
    /// Field reads of structs declared in another file, with the field's declared position.
    pub extern_field_reads: Vec<(HirExprId, u32)>,
    /// References in ghost code to a signed machine constant, with the bits of its value.
    pub signed_const_refs: Vec<(HirExprId, u64)>,
    /// Initializers of the `let` statements written without a type.
    pub inferred_inits: Vec<HirExprId>,
    /// Calls written `receiver.method(..)`.
    pub method_syntax_calls: Vec<HirExprId>,
    /// Applications of a function value that is not a `ghost fn`, whose contract nothing checks.
    pub unchecked_applies: Vec<HirExprId>,
    /// Each method item with the number of its generics that are its `impl`'s.
    pub method_impl_generics: Vec<(HirItemId, usize)>,
    /// Names of the methods some `trait` or `impl` declares with `&mut self`.
    pub mut_methods: Vec<String>,
    /// Calls the type checker resolved to a function of another file, by expression.
    pub cross_calls: Vec<(HirExprId, DefId)>,
    /// Function items with a written name, by the byte offset of the name.
    pub fn_name_sites: Vec<(u32, HirItemId)>,
    /// The `cross_calls` answered by a function that the same `--file` run verifies, with what
    /// lowering the call as a direct one needs. Set by the driver.
    pub linked_calls: Vec<(HirExprId, LinkedCallee)>,
    /// Lowered for a `--file` run, whose definitions come from several files: only a call the
    /// type checker resolved binds to one.
    pub file_scoped: bool,
    /// Names, hashed as Core0 refers to them, that name a function outside the run's files.
    pub foreign_names: Vec<u64>,
    /// The call cycles that `decreases` measures end, which the walk checks.
    pub measured_cycles: Vec<Vec<HirItemId>>,
    /// The index of each item's file, when several files are lowered together.
    pub item_files: Vec<u32>,
    /// The same for each entry of `unsupported`.
    pub unsupported_files: Vec<u32>,
    /// Calls into other files of a `--file` run whose function declares a `std` or `lang` result.
    pub std_results: Vec<HirExprId>,
}

/// A function of another file of a `--file` run, as a call to it is lowered.
pub struct LinkedCallee {
    /// Its `FunId` in its own file's Core0 program.
    pub fid: u64,
    /// The name of the callee, for diagnostics.
    pub path: String,
    /// Per executable parameter: taken by `&mut`, and passed by value.
    pub is_mut: Vec<bool>,
    pub by_value: Vec<bool>,
}

impl Drop for LinkedCallee {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LinkedCallee { fid: _, path, is_mut, by_value } = self;
        let _ = (path, is_mut, by_value);
    }
}

impl Drop for HirArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HirArena {
            crate_name,
            crate_source_hash: _,
            items,
            mods,
            bodies,
            exprs,
            stmts,
            pats,
            types,
            locals,
            rows,
            clauses,
            attrs,
            fields,
            variants,
            generics,
            loan_sets,
            impl_self_names,
            trait_impl_methods,
            dispatch_calls,
            compound_self_methods,
            param_calls,
            row_overreach,
            row_unseen,
            extern_effects,
            drop_effects,
            callbacks,
            assoc_names,
            unknown_callees,
            certifying: _,
            defer_unknown: _,
            absorbed,
            kernel_items,
            lean_items,
            oversized_lits,
            unplaced_lits,
            unresolved_paths,
            ambiguous_methods,
            unchecked_contracts,
            unverified_bodies,
            unbound_kernel_specs,
            dep_spec_names,
            dep_spec_methods,
            own_methods,
            main_item: _,
            unsupported,
            hand_eq_items,
            extern_field_reads,
            signed_const_refs,
            inferred_inits,
            method_syntax_calls,
            unchecked_applies,
            method_impl_generics,
            mut_methods,
            cross_calls,
            fn_name_sites,
            linked_calls,
            file_scoped,
            foreign_names,
            measured_cycles,
            item_files,
            unsupported_files,
            std_results,
        } = self;
        let _ = (
            crate_name, items, mods, bodies, exprs, stmts, pats, types,
            locals, rows, clauses, attrs, fields, variants, generics, loan_sets, impl_self_names,
            kernel_items, lean_items, oversized_lits, unplaced_lits, unresolved_paths, ambiguous_methods,
            unchecked_contracts, unverified_bodies, unbound_kernel_specs, dep_spec_names, dep_spec_methods, own_methods, unsupported,
            hand_eq_items, extern_field_reads, signed_const_refs, inferred_inits, method_syntax_calls, unchecked_applies, method_impl_generics,
            mut_methods, trait_impl_methods, dispatch_calls, compound_self_methods, param_calls, row_overreach, row_unseen,
            cross_calls, fn_name_sites, linked_calls, file_scoped, foreign_names, measured_cycles, item_files, unsupported_files, std_results,
        );
    }
}

impl HirArena {
    /// Creates an empty `HirArena` pre-seeded with `HirRowId::EMPTY` and `LoanSetId::STATIC`.
    pub fn new(crate_name: String, crate_source_hash: Digest) -> (arena: HirArena) with Alloc
        ensures arena.rows.len() == 1usize && arena.loan_sets.len() == 1usize
    {
        let mut rows: Vec<HirEffectRow> = Vec::with_capacity(1usize);
        rows.push(HirEffectRow::empty(true, Option::None, false));
        let mut loan_sets: Vec<LoanSet> = Vec::with_capacity(1usize);
        loan_sets.push(LoanSet {
            origins: Vec::new(),
            explicit_from: false,
        });
        HirArena {
            crate_name,
            crate_source_hash,
            items: Vec::new(),
            mods: Vec::new(),
            bodies: Vec::new(),
            exprs: Vec::new(),
            stmts: Vec::new(),
            pats: Vec::new(),
            types: Vec::new(),
            locals: Vec::new(),
            rows,
            clauses: Vec::new(),
            attrs: Vec::new(),
            fields: Vec::new(),
            variants: Vec::new(),
            generics: Vec::new(),
            loan_sets,
            impl_self_names: Vec::new(),
            trait_impl_methods: Vec::new(),
            dispatch_calls: Vec::new(),
            external_dispatch: Vec::new(),
            callbacks: HashMap::new(),
            compound_self_methods: Vec::new(),
            param_calls: Vec::new(),
            row_overreach: Vec::new(),
            row_unseen: Vec::new(),
            extern_effects: Vec::new(),
            drop_effects: HashMap::new(),
            assoc_names: Vec::new(),
            unknown_callees: Vec::new(),
            certifying: false,
            defer_unknown: false,
            absorbed: Vec::new(),
            kernel_items: Vec::new(),
            lean_items: Vec::new(),
            oversized_lits: Vec::new(),
            unplaced_lits: Vec::new(),
            unresolved_paths: Vec::new(),
            ambiguous_methods: Vec::new(),
            unchecked_contracts: Vec::new(),
            unverified_bodies: Vec::new(),
            unbound_kernel_specs: Vec::new(),
            dep_spec_names: Vec::new(),
            dep_spec_methods: Vec::new(),
            own_methods: Vec::new(),
            main_item: Option::None,
            unsupported: Vec::new(),
            hand_eq_items: Vec::new(),
            extern_field_reads: Vec::new(),
            signed_const_refs: Vec::new(),
            inferred_inits: Vec::new(),
            method_syntax_calls: Vec::new(),
            unchecked_applies: Vec::new(),
            method_impl_generics: Vec::new(),
            mut_methods: Vec::new(),
            cross_calls: Vec::new(),
            fn_name_sites: Vec::new(),
            linked_calls: Vec::new(),
            file_scoped: false,
            foreign_names: Vec::new(),
            measured_cycles: Vec::new(),
            item_files: Vec::new(),
            unsupported_files: Vec::new(),
            std_results: Vec::new(),
        }
    }

    /// The function of another file that the call `e` is linked to.
    pub fn linked_call(&self, e: HirExprId) -> Option<&LinkedCallee> {
        for i in 0usize..self.linked_calls.len() {
            if self.linked_calls[i].0 == e { return Option::Some(&self.linked_calls[i].1); }
        }
        Option::None
    }

    /// Whether the Core0 name hash `raw` names a function outside the files of a `--file` run.
    pub fn is_foreign_name(&self, raw: u64) -> bool {
        for i in 0usize..self.foreign_names.len() {
            if self.foreign_names[i] == raw { return true; }
        }
        false
    }

    // ---- Arena Count Accessors ----------------------------------------------------------------------

    /// Number of top-level and associated items in `self`.
    pub open(pub) fn item_count(&self) -> (n: usize)
        ensures n == self.items.len()
    {
        self.items.len()
    }

    /// Number of modules in `self`.
    pub open(pub) fn mod_count(&self) -> (n: usize)
        ensures n == self.mods.len()
    {
        self.mods.len()
    }

    /// Number of bodies in `self`.
    pub open(pub) fn body_count(&self) -> (n: usize)
        ensures n == self.bodies.len()
    {
        self.bodies.len()
    }

    /// Number of expressions in `self`.
    pub open(pub) fn expr_count(&self) -> (n: usize)
        ensures n == self.exprs.len()
    {
        self.exprs.len()
    }

    /// Number of statements in `self`.
    pub open(pub) fn stmt_count(&self) -> (n: usize)
        ensures n == self.stmts.len()
    {
        self.stmts.len()
    }

    /// Number of patterns in `self`.
    pub open(pub) fn pat_count(&self) -> (n: usize)
        ensures n == self.pats.len()
    {
        self.pats.len()
    }

    /// Number of interned types in `self`.
    pub open(pub) fn ty_count(&self) -> (n: usize)
        ensures n == self.types.len()
    {
        self.types.len()
    }

    /// Number of locals in `self`.
    pub open(pub) fn local_count(&self) -> (n: usize)
        ensures n == self.locals.len()
    {
        self.locals.len()
    }

    /// Number of effect rows in `self` (always `>= 1` due to `HirRowId::EMPTY`).
    pub open(pub) fn row_count(&self) -> (n: usize)
        ensures n == self.rows.len()
    {
        self.rows.len()
    }

    /// Number of contract/invariant/decreases clauses in `self`.
    pub open(pub) fn clause_count(&self) -> (n: usize)
        ensures n == self.clauses.len()
    {
        self.clauses.len()
    }

    /// Number of attributes in `self`.
    pub open(pub) fn attr_count(&self) -> (n: usize)
        ensures n == self.attrs.len()
    {
        self.attrs.len()
    }

    /// Number of struct/variant fields in `self`.
    pub open(pub) fn field_count(&self) -> (n: usize)
        ensures n == self.fields.len()
    {
        self.fields.len()
    }

    /// Number of enum variants in `self`.
    pub open(pub) fn variant_count(&self) -> (n: usize)
        ensures n == self.variants.len()
    {
        self.variants.len()
    }

    /// Number of generic parameters in `self`.
    pub open(pub) fn generic_count(&self) -> (n: usize)
        ensures n == self.generics.len()
    {
        self.generics.len()
    }

    /// Number of loan sets in `self` (always `>= 1` due to `LoanSetId::STATIC`).
    pub open(pub) fn loan_set_count(&self) -> (n: usize)
        ensures n == self.loan_sets.len()
    {
        self.loan_sets.len()
    }

    // ---- Arena Lookup Accessors ---------------------------------------------------------------------

    /// Borrows item `id` from `self.items`.
    pub fn item(&self, id: HirItemId) -> (it: &HirItem)
        requires (id.index() as usize) < self.items.len()
        ensures it.id == id
    {
        &self.items[id.index() as usize]
    }

    /// Checked lookup of item `id`.
    pub fn get_item(&self, id: HirItemId) -> (it: Option<&HirItem>)
        ensures it.is_some() <==> ((id.index() as usize) < self.items.len())
    {
        self.items.get(id.index() as usize)
    }

    /// Borrows module `id` from `self.mods`.
    pub fn hir_mod(&self, id: HirModId) -> (m: &HirMod)
        requires (id.index() as usize) < self.mods.len()
        ensures m.id == id
    {
        &self.mods[id.index() as usize]
    }

    /// Checked lookup of module `id`.
    pub fn get_mod(&self, id: HirModId) -> (m: Option<&HirMod>)
        ensures m.is_some() <==> ((id.index() as usize) < self.mods.len())
    {
        self.mods.get(id.index() as usize)
    }

    /// Borrows body `id` from `self.bodies`.
    pub fn body(&self, id: HirBodyId) -> (b: &HirBody)
        requires (id.index() as usize) < self.bodies.len()
        ensures b.id == id
    {
        &self.bodies[id.index() as usize]
    }

    /// Checked lookup of body `id`.
    pub fn get_body(&self, id: HirBodyId) -> (b: Option<&HirBody>)
        ensures b.is_some() <==> ((id.index() as usize) < self.bodies.len())
    {
        self.bodies.get(id.index() as usize)
    }

    /// Borrows expression `id` from `self.exprs`.
    pub fn expr(&self, id: HirExprId) -> (e: &HirExpr)
        requires (id.index() as usize) < self.exprs.len()
        ensures e.id == id
    {
        &self.exprs[id.index() as usize]
    }

    /// Whether there is a method call `recv.name(..)` that lowering did not resolve: its extern stub
    /// is the bare `name`, which is not an imported function of that name.
    pub fn has_unresolved_method_call(&self, name: &str) -> bool with Alloc {
        for i in 0usize..self.exprs.len() {
            let HirExprKind::CallValue { callee_expr, args: _ } = &self.exprs[i].kind else { continue; };
            let Option::Some(callee) = self.get_expr(*callee_expr) else { continue; };
            let HirExprKind::Field { base, field_index: _, field_name: Option::Some(n), field_is_ghost: _ } =
                &callee.kind else { continue; };
            // A call of a path is written as a field of `()`.
            let Option::Some(recv) = self.get_expr(*base) else { continue; };
            if let HirExprKind::TupleLit(es) = &recv.kind { if es.len() == 0usize { continue; } }
            let comps = n.components();
            if comps.len() == 1usize {
                if let NameComponent::Str(s) = &comps[0usize] { if s.as_str() == name { return true; } }
            }
        }
        false
    }

    /// A built-in method call is `CallValue { callee_expr: Field { base: r }, args: [r, ..] }`. A
    /// walk that follows both edges sees `r` twice, so `n` chained calls cost 2^n.
    pub fn callee_is_field_of_receiver(&self, callee: HirExprId, args: &Vec<(HirExprId, bool)>) -> bool {
        if args.len() == 0usize { return false; }
        let Option::Some(c) = self.get_expr(callee) else { return false; };
        match &c.kind {
            HirExprKind::Field { base, .. } => base.index() == args[0usize].0.index(),
            _ => false,
        }
    }

    /// Checked lookup of expression `id`.
    pub fn get_expr(&self, id: HirExprId) -> (e: Option<&HirExpr>)
        ensures e.is_some() <==> ((id.index() as usize) < self.exprs.len())
    {
        self.exprs.get(id.index() as usize)
    }

    /// Borrows statement `id` from `self.stmts`.
    pub fn stmt(&self, id: HirStmtId) -> (s: &HirStmt)
        requires (id.index() as usize) < self.stmts.len()
        ensures s.id == id
    {
        &self.stmts[id.index() as usize]
    }

    /// Checked lookup of statement `id`.
    pub fn get_stmt(&self, id: HirStmtId) -> (s: Option<&HirStmt>)
        ensures s.is_some() <==> ((id.index() as usize) < self.stmts.len())
    {
        self.stmts.get(id.index() as usize)
    }

    /// Borrows pattern `id` from `self.pats`.
    pub fn pat(&self, id: HirPatId) -> (p: &HirPat)
        requires (id.index() as usize) < self.pats.len()
        ensures p.id == id
    {
        &self.pats[id.index() as usize]
    }

    /// Checked lookup of pattern `id`.
    pub fn get_pat(&self, id: HirPatId) -> (p: Option<&HirPat>)
        ensures p.is_some() <==> ((id.index() as usize) < self.pats.len())
    {
        self.pats.get(id.index() as usize)
    }

    /// Borrows type `id` from `self.types`.
    pub fn ty(&self, id: HirTyId) -> (t: &HirType)
        requires (id.index() as usize) < self.types.len()
        ensures true
    {
        &self.types[id.index() as usize]
    }

    /// Checked lookup of type `id`.
    pub fn get_ty(&self, id: HirTyId) -> (t: Option<&HirType>)
        ensures t.is_some() <==> ((id.index() as usize) < self.types.len())
    {
        self.types.get(id.index() as usize)
    }

    /// Borrows effect row `id` from `self.rows`.
    pub fn row(&self, id: HirRowId) -> (r: &HirEffectRow)
        requires (id.index() as usize) < self.rows.len()
        ensures true
    {
        &self.rows[id.index() as usize]
    }

    /// Checked lookup of effect row `id`.
    pub fn get_row(&self, id: HirRowId) -> (r: Option<&HirEffectRow>)
        ensures r.is_some() <==> ((id.index() as usize) < self.rows.len())
    {
        self.rows.get(id.index() as usize)
    }

    /// Borrows local `id` from `self.locals`.
    pub fn local(&self, id: HirLocalId) -> (l: &HirLocal)
        requires (id.index() as usize) < self.locals.len()
        ensures l.id == id
    {
        &self.locals[id.index() as usize]
    }

    /// Checked lookup of local `id`.
    pub fn get_local(&self, id: HirLocalId) -> (l: Option<&HirLocal>)
        ensures l.is_some() <==> ((id.index() as usize) < self.locals.len())
    {
        self.locals.get(id.index() as usize)
    }

    /// Borrows clause `id` from `self.clauses`.
    pub fn clause(&self, id: HirClauseId) -> (c: &HirClause)
        requires (id.index() as usize) < self.clauses.len()
        ensures c.id == id
    {
        &self.clauses[id.index() as usize]
    }

    /// Checked lookup of clause `id`.
    pub fn get_clause(&self, id: HirClauseId) -> (c: Option<&HirClause>)
        ensures c.is_some() <==> ((id.index() as usize) < self.clauses.len())
    {
        self.clauses.get(id.index() as usize)
    }

    /// Borrows attribute `id` from `self.attrs`.
    pub fn attr(&self, id: HirAttrId) -> (a: &HirAttr)
        requires (id.index() as usize) < self.attrs.len()
        ensures a.id == id
    {
        &self.attrs[id.index() as usize]
    }

    /// Borrows field `id` from `self.fields`.
    pub fn field(&self, id: HirFieldId) -> (f: &HirField)
        requires (id.index() as usize) < self.fields.len()
        ensures f.id == id
    {
        &self.fields[id.index() as usize]
    }

    /// Borrows enum variant `id` from `self.variants`.
    pub fn variant(&self, id: HirVariantId) -> (v: &HirVariant)
        requires (id.index() as usize) < self.variants.len()
        ensures v.id == id
    {
        &self.variants[id.index() as usize]
    }

    /// Borrows generic parameter `id` from `self.generics`.
    pub fn generic(&self, id: HirGenericId) -> (g: &HirGenericParam)
        requires (id.index() as usize) < self.generics.len()
        ensures g.id == id
    {
        &self.generics[id.index() as usize]
    }

    /// Borrows loan set `id` from `self.loan_sets`.
    pub fn loan_set(&self, id: LoanSetId) -> (ls: &LoanSet)
        requires (id.index() as usize) < self.loan_sets.len()
        ensures true
    {
        &self.loan_sets[id.index() as usize]
    }

    // ---- Arena Push & Typed Node Constructors -------------------------------------------------------

    /// Appends a freshly allocated `HirItem` (stamping its slot `id`) and returns its `HirItemId`.
    pub fn push_item(&mut self, item: HirItem) -> (id: HirItemId) with Alloc
        ensures self.items.len() == old(self).items.len() + 1usize
            && (id.index() as usize) == old(self).items.len()
    {
        let mut slot = item;
        let id = HirItemId(u32::truncate(self.items.len()));
        slot.id = id;
        self.items.push(slot);
        id
    }

    /// Allocates a `HirItem` from parts, stamps its `HirItemId`, and returns its handle.
    pub fn alloc_item(
        &mut self,
        parent_mod: HirModId,
        name: Name,
        vis: Visibility,
        generics: Vec<HirGenericId>,
        attrs: Vec<HirAttrId>,
        kind: HirItemKind,
        origin_hygiene: HirHygieneMark,
        span: SourceSpan,
    ) -> (id: HirItemId) with Alloc
        ensures self.items.len() == old(self).items.len() + 1usize
            && (id.index() as usize) == old(self).items.len()
    {
        let id = HirItemId(u32::truncate(self.items.len()));
        self.items.push(HirItem {
            id,
            parent_mod,
            name,
            vis,
            generics,
            attrs,
            kind,
            origin_hygiene,
            span,
        });
        id
    }

    /// Appends a `HirMod` (stamping its slot `id`) and returns its `HirModId`.
    pub fn alloc_mod(
        &mut self,
        parent: Option<HirModId>,
        name: Name,
        vis: Visibility,
        span: SourceSpan,
    ) -> (id: HirModId) with Alloc
        ensures self.mods.len() == old(self).mods.len() + 1usize
            && (id.index() as usize) == old(self).mods.len()
    {
        let id = HirModId(u32::truncate(self.mods.len()));
        self.mods.push(HirMod {
            id,
            parent,
            name,
            vis,
            items: Vec::new(),
            auto_rule_mods: Vec::new(),
            span,
        });
        id
    }

    /// Registers `item_id` in module `mod_id`'s item list.
    pub fn register_item_in_mod(&mut self, mod_id: HirModId, item_id: HirItemId) with Alloc
        requires (mod_id.index() as usize) < self.mods.len()
        ensures self.mods.len() == old(self).mods.len()
    {
        self.mods.update(mod_id.index() as usize, |m| {
            m.items.push(item_id);
        });
    }

    /// Appends a `HirBody` (stamping its slot `id`) and returns its `HirBodyId`.
    pub fn alloc_body(
        &mut self,
        owner: HirItemId,
        params: Vec<HirLocalId>,
        root: HirExprId,
        mode: HirMode,
        span: SourceSpan,
    ) -> (id: HirBodyId) with Alloc
        ensures self.bodies.len() == old(self).bodies.len() + 1usize
            && (id.index() as usize) == old(self).bodies.len()
    {
        let id = HirBodyId(u32::truncate(self.bodies.len()));
        self.bodies.push(HirBody {
            id,
            owner,
            params,
            root,
            mode,
            span,
        });
        id
    }

    /// Appends a `HirExpr` (stamping its slot `id`) and returns its `HirExprId`.
    pub fn alloc_expr(
        &mut self,
        kind: HirExprKind,
        ty: HirTyId,
        mode: HirMode,
        hygiene: HirHygieneMark,
        span: SourceSpan,
    ) -> (id: HirExprId) with Alloc
        ensures self.exprs.len() == old(self).exprs.len() + 1usize
            && (id.index() as usize) == old(self).exprs.len()
    {
        let id = HirExprId(u32::truncate(self.exprs.len()));
        self.exprs.push(HirExpr {
            id,
            kind,
            ty,
            mode,
            hygiene,
            span,
        });
        id
    }

    /// Appends a `HirStmt` (stamping its slot `id`) and returns its `HirStmtId`.
    pub fn alloc_stmt(
        &mut self,
        kind: HirStmtKind,
        mode: HirMode,
        span: SourceSpan,
    ) -> (id: HirStmtId) with Alloc
        ensures self.stmts.len() == old(self).stmts.len() + 1usize
            && (id.index() as usize) == old(self).stmts.len()
    {
        let id = HirStmtId(u32::truncate(self.stmts.len()));
        self.stmts.push(HirStmt {
            id,
            kind,
            mode,
            span,
        });
        id
    }

    /// Appends a `HirPat` (stamping its slot `id`) and returns its `HirPatId`.
    pub fn alloc_pat(
        &mut self,
        kind: HirPatKind,
        ty: HirTyId,
        mode: HirMode,
        is_refutable: bool,
        span: SourceSpan,
    ) -> (id: HirPatId) with Alloc
        ensures self.pats.len() == old(self).pats.len() + 1usize
            && (id.index() as usize) == old(self).pats.len()
    {
        let id = HirPatId(u32::truncate(self.pats.len()));
        self.pats.push(HirPat {
            id,
            kind,
            ty,
            mode,
            is_refutable,
            span,
        });
        id
    }

    /// Appends a `HirType` and returns its `HirTyId`.
    pub fn alloc_ty(&mut self, ty: HirType) -> (id: HirTyId) with Alloc
        ensures self.types.len() == old(self).types.len() + 1usize
            && (id.index() as usize) == old(self).types.len()
    {
        let id = HirTyId(u32::truncate(self.types.len()));
        self.types.push(ty);
        id
    }

    /// Allocates an integer type `HirType::Int(kind)`.
    pub fn alloc_int_ty(&mut self, kind: IntKind) -> (id: HirTyId) with Alloc
        ensures self.types.len() == old(self).types.len() + 1usize
    {
        self.alloc_ty(HirType::Int(kind))
    }

    /// Appends a `HirLocal` (stamping its slot `id`) and returns its `HirLocalId`.
    pub fn alloc_local(
        &mut self,
        name: Name,
        ty: HirTyId,
        mode: HirMode,
        linearity: Linearity,
        is_mut: bool,
        is_param: bool,
        is_result_binder: bool,
        hygiene: HirHygieneMark,
        span: SourceSpan,
    ) -> (id: HirLocalId) with Alloc
        ensures self.locals.len() == old(self).locals.len() + 1usize
            && (id.index() as usize) == old(self).locals.len()
    {
        let id = HirLocalId(u32::truncate(self.locals.len()));
        self.locals.push(HirLocal {
            id,
            name,
            ty,
            mode,
            linearity,
            is_mut,
            is_param,
            is_result_binder,
            hygiene,
            span,
        });
        id
    }

    /// Appends an effect row and returns its `HirRowId`.
    pub fn push_row(&mut self, row: HirEffectRow) -> (id: HirRowId) with Alloc
        ensures self.rows.len() == old(self).rows.len() + 1usize
            && (id.index() as usize) == old(self).rows.len()
    {
        let id = HirRowId(u32::truncate(self.rows.len()));
        self.rows.push(row);
        id
    }

    /// Canonicalizes `row` and interns empty unspanned rows to `HirRowId::EMPTY`.
    pub fn alloc_canonical_row(&mut self, row: HirEffectRow) -> (id: HirRowId) with Alloc
        requires self.rows.len() >= 1usize
        ensures (id.index() as usize) < self.rows.len()
    {
        let mut canon = row;
        canon.canonicalize();
        if canon.atoms.len() == 0usize && canon.written_span.is_none() && !canon.is_inferred {
            HirRowId::EMPTY
        } else {
            self.push_row(canon)
        }
    }

    /// Appends a `HirClause` (stamping its slot `id`) and returns its `HirClauseId`.
    pub fn alloc_clause(
        &mut self,
        kind: ClauseKind,
        label: Option<Name>,
        expr: HirExprId,
        by_step: Option<HirByStep>,
        span: SourceSpan,
    ) -> (id: HirClauseId) with Alloc
        ensures self.clauses.len() == old(self).clauses.len() + 1usize
            && (id.index() as usize) == old(self).clauses.len()
    {
        let id = HirClauseId(u32::truncate(self.clauses.len()));
        self.clauses.push(HirClause {
            id,
            kind,
            label,
            expr,
            by_step,
            span,
        });
        id
    }

    /// Appends a `HirAttr` (stamping its slot `id`) and returns its `HirAttrId`.
    pub fn alloc_attr(
        &mut self,
        kind: HirAttrKind,
        is_inner: bool,
        span: SourceSpan,
    ) -> (id: HirAttrId) with Alloc
        ensures self.attrs.len() == old(self).attrs.len() + 1usize
            && (id.index() as usize) == old(self).attrs.len()
    {
        let id = HirAttrId(u32::truncate(self.attrs.len()));
        self.attrs.push(HirAttr {
            id,
            kind,
            is_inner,
            span,
        });
        id
    }

    /// Appends a `HirField` (stamping its slot `id`) and returns its `HirFieldId`.
    pub fn alloc_field(
        &mut self,
        name: Option<Name>,
        index: usize,
        ty: HirTyId,
        vis: Visibility,
        mode: HirMode,
        linearity: Linearity,
        span: SourceSpan,
    ) -> (id: HirFieldId) with Alloc
        ensures self.fields.len() == old(self).fields.len() + 1usize
            && (id.index() as usize) == old(self).fields.len()
    {
        let id = HirFieldId(u32::truncate(self.fields.len()));
        self.fields.push(HirField {
            id,
            name,
            index,
            ty,
            vis,
            mode,
            linearity,
            span,
        });
        id
    }

    /// Appends a `HirVariant` (stamping its slot `id`) and returns its `HirVariantId`.
    pub fn alloc_variant(
        &mut self,
        name: Name,
        fields: Vec<HirFieldId>,
        span: SourceSpan,
    ) -> (id: HirVariantId) with Alloc
        ensures self.variants.len() == old(self).variants.len() + 1usize
            && (id.index() as usize) == old(self).variants.len()
    {
        let id = HirVariantId(u32::truncate(self.variants.len()));
        self.variants.push(HirVariant {
            id,
            name,
            fields,
            span,
        });
        id
    }

    /// Appends a `HirGenericParam` (stamping its slot `id`) and returns its `HirGenericId`.
    pub fn alloc_generic(
        &mut self,
        name: Name,
        kind: HirGenericKind,
        span: SourceSpan,
    ) -> (id: HirGenericId) with Alloc
        ensures self.generics.len() == old(self).generics.len() + 1usize
            && (id.index() as usize) == old(self).generics.len()
    {
        let id = HirGenericId(u32::truncate(self.generics.len()));
        self.generics.push(HirGenericParam {
            id,
            name,
            kind,
            span,
        });
        id
    }

    /// Appends a `LoanSet` (returning `LoanSetId::STATIC` for empty non-explicit sets).
    pub fn alloc_loan_set(&mut self, origins: Vec<LoanOrigin>, explicit_from: bool) -> (id: LoanSetId) with Alloc
        requires self.loan_sets.len() >= 1usize
        ensures (id.index() as usize) < self.loan_sets.len()
    {
        if origins.len() == 0usize && !explicit_from {
            LoanSetId::STATIC
        } else {
            let id = LoanSetId(u32::truncate(self.loan_sets.len()));
            self.loan_sets.push(LoanSet { origins, explicit_from });
            id
        }
    }

    // ---- Lowering & Structural Query Helpers --------------------------------------------------------

    /// Checks whether `ty` is `Sized` (`[T]` and `str` are the only `!Sized` primitive types;
    /// generic params consult `HirGenericKind::Type.is_sized`).
    pub fn is_ty_sized(&self, ty: HirTyId) -> (sized: bool)
        ensures true
    {
        self.is_ty_sized_bounded(ty, 64u32)
    }

    fn is_ty_sized_bounded(&self, ty: HirTyId, limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        match self.get_ty(ty) {
            Option::None => true,
            Option::Some(t) => match t {
                HirType::Str | HirType::Slice(_) => false,
                HirType::GenericParam(gid) => {
                    if (gid.index() as usize) < self.generics.len() {
                        match &self.generics[gid.index() as usize].kind {
                            HirGenericKind::Type { is_sized, .. } => *is_sized,
                            _ => true,
                        }
                    } else {
                        true
                    }
                }
                HirType::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        if !self.is_ty_sized_bounded(elems[i], limit - 1u32) {
                            return false;
                        }
                    }
                    true
                }
                HirType::Adt { item, args: _ } => {
                    if (item.index() as usize) < self.items.len() {
                        match &self.items[item.index() as usize].kind {
                            HirItemKind::Struct { fields, .. } => {
                                if fields.len() == 0usize {
                                    true
                                } else {
                                    let last_fid = fields[fields.len() - 1usize];
                                    if (last_fid.index() as usize) < self.fields.len() {
                                        self.is_ty_sized_bounded(
                                            self.fields[last_fid.index() as usize].ty,
                                            limit - 1u32,
                                        )
                                    } else {
                                        true
                                    }
                                }
                            }
                            _ => true,
                        }
                    } else {
                        true
                    }
                }
                _ => true,
            },
        }
    }

    /// Checks whether `ty` is `linear` (`!Discard`), requiring explicit consumption on every path.
    pub fn is_ty_linear(&self, ty: HirTyId) -> (linear: bool)
        ensures true
    {
        self.is_ty_linear_bounded(ty, 64u32)
    }

    fn is_ty_linear_bounded(&self, ty: HirTyId, limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        match self.get_ty(ty) {
            Option::None => false,
            Option::Some(t) => match t {
                HirType::GenericParam(gid) => {
                    if (gid.index() as usize) < self.generics.len() {
                        match &self.generics[gid.index() as usize].kind {
                            HirGenericKind::Type { is_discard, .. } => !(*is_discard),
                            _ => false,
                        }
                    } else {
                        false
                    }
                }
                HirType::Array { elem, len: _ } => self.is_ty_linear_bounded(*elem, limit - 1u32),
                HirType::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        if self.is_ty_linear_bounded(elems[i], limit - 1u32) {
                            return true;
                        }
                    }
                    false
                }
                HirType::Adt { item, args } => {
                    if (item.index() as usize) < self.items.len() {
                        match &self.items[item.index() as usize].kind {
                            HirItemKind::Struct { is_linear, .. }
                            | HirItemKind::Enum { is_linear, .. }
                            | HirItemKind::TypeAlias { is_linear, .. } => {
                                if *is_linear {
                                    return true;
                                }
                            }
                            _ => {}
                        }
                    }
                    for i in 0usize..args.len() {
                        if self.is_ty_linear_bounded(args[i], limit - 1u32) {
                            return true;
                        }
                    }
                    false
                }
                _ => false,
            },
        }
    }

    /// Returns the root-to-item module `Name` prefix for `item`.
    pub fn item_scope_names(&self, item: HirItemId) -> (scope: Vec<Name>) with Alloc
        requires (item.index() as usize) < self.items.len()
        ensures scope.len() >= 1usize
    {
        let it = &self.items[item.index() as usize];
        let mut rev_mods: Vec<usize> = Vec::new();
        let mut cur_mod = it.parent_mod;
        for _ in 0usize..self.mods.len() {
            let idx = cur_mod.index() as usize;
            if idx >= self.mods.len() {
                break;
            }
            let m = &self.mods[idx];
            if !m.name.is_anonymous() {
                rev_mods.push(idx);
            }
            match m.parent {
                Option::Some(p) => {
                    if p == cur_mod {
                        break;
                    }
                    cur_mod = p;
                }
                Option::None => break,
            }
        }
        let mut scope: Vec<Name> = Vec::with_capacity(rev_mods.len() + 1usize);
        let mut k = rev_mods.len();
        while k > 0usize
            decreases k
        {
            k -= 1usize;
            scope.push(self.mods[rev_mods[k]].name.clone());
        }
        scope.push(it.name.clone());
        scope
    }

    /// Canonical obligation label `<scope>.<kind>[(<anchor>)]` with zero `#k` positional ordinals.
    pub fn make_ob_label(
        &self,
        item: HirItemId,
        loop_label: Option<Name>,
        kind: ObKind,
        clause_name: Option<Name>,
        anchor: String,
    ) -> (lbl: ObLabel) with Alloc
        requires (item.index() as usize) < self.items.len()
        ensures lbl.kind == kind
    {
        let mut scope = self.item_scope_names(item);
        match loop_label {
            Option::Some(ll) => {
                scope.push(ll);
            }
            Option::None => {}
        }
        match clause_name {
            Option::Some(cn) => ObLabel::with_clause(scope, kind, cn, anchor),
            Option::None => ObLabel::new(scope, kind, anchor),
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Visibility minimum is symmetric in rank and never exceeds either argument.
#[simp]
pub law vis_min_bounds(a: Visibility, b: Visibility)
    ensures a.min_with(b).rank() <= a.rank() && a.min_with(b).rank() <= b.rank()
    by crush([Visibility::min_with, Visibility::rank]);

/// Default `OpenScope` for `HirMode::Exec` is `Closed` and for `HirMode::Ghost` is `Module`.
#[simp]
pub law default_open_by_mode()
    ensures HirMode::Exec.default_open_scope() == OpenScope::Closed
        && HirMode::Ghost.default_open_scope() == OpenScope::Module
    by crush([HirMode::default_open_scope]);

/// `OpenScope::Closed` and `OpenScope::Module` are valid for every item visibility.
pub law module_open_always_bounded(vis: Visibility)
    ensures OpenScope::Closed.bounded_by(vis) && OpenScope::Module.bounded_by(vis)
    by crush([OpenScope::bounded_by, OpenScope::max_for_visibility, OpenScope::rank]);

/// `OpenScope::Pub` is bounded only by `Visibility::Pub`.
pub law pub_open_requires_pub_vis(vis: Visibility)
    ensures OpenScope::Pub.bounded_by(vis) <==> (vis == Visibility::Pub)
    by crush([OpenScope::bounded_by, OpenScope::max_for_visibility, OpenScope::rank]);

/// Every `BuiltinAttrKind` that binds a trust or ABI primitive is forbidden inside item-comptime expansions.
pub law binding_attrs_forbidden_in_expansion()
    ensures BuiltinAttrKind::Prim.is_forbidden_in_expansion()
        && BuiltinAttrKind::Kernel.is_forbidden_in_expansion()
        && BuiltinAttrKind::ExtOp.is_forbidden_in_expansion()
        && BuiltinAttrKind::Lang.is_forbidden_in_expansion()
        && BuiltinAttrKind::Ffi.is_forbidden_in_expansion()
        && BuiltinAttrKind::Syscall.is_forbidden_in_expansion()
        && BuiltinAttrKind::Target.is_forbidden_in_expansion()
        && BuiltinAttrKind::Attribute.is_forbidden_in_expansion()
    by crush([BuiltinAttrKind::is_forbidden_in_expansion]);

/// Row-variable-safe atom sequences never contain `div` or `trap`.
pub law row_var_safe_excludes_partiality(atoms: Seq<EffectAtom>)
    requires atoms_row_var_safe(atoms)
    ensures !atoms_has_div(atoms) && !atoms_has_trap(atoms)
    by crush([atoms_row_var_safe]);
