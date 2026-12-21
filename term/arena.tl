//! Maximal-sharing hash-consed binary DAG `TermArena` and `TermId(u32)` (`term/arena.tl`).
//!
//! The single home of `TermId(u32)` (re-exported by `door`) and the
//! kernel-term binary DAG storage backing `term/hashcons`, `term/debruijn`, `term/merkle`,
//! `term/build`, `export/ndjson`, and `kernel/view`.
//!
//! Key architectural invariants:
//! - **Maximal-sharing DAG**: every `LevelId` and `TermId` slot references strictly smaller child
//!   IDs (`child < id`), guaranteeing acyclicity, structural termination on `id.index()`, and
//!   forward-free dense NDJSON export.
//! - **Linear `let` sharing**: `TermNode::LetE { ty, val, body }` is stored as a first-class DAG
//!   node so proof terms stay linear in size.
//! - **Binder display names excluded from hashes**: `Lam`, `ForallE`, and `LetE` nodes omit binder
//!   display names from `TermNode`, structural equality, bucket hashes, and BLAKE3 Merkle hashes;
//!   display names live exclusively in `BinderSideTable`.
//! - **O(1) cached metadata per node**: every `TermId` caches `loose_bvar_bound: u32` (`has_bvar` is
//!   `loose_bvar_bound > 0`), `has_fvar: bool`, `has_level_param: bool`, `dag_depth: u32`, and
//!   `hash64: u64` — eliminating exponential `2^N` DAG traversals during shifting, instantiation,
//!   and abstraction (`Cx::has_bvar` blowup).

use crate::names::{MAX_NAME_ID, Name, NameId, NameTable};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::fmt::{Debug, Display, FmtError, Write, dec};
use std::hash::{FxHasher, Hash, Hasher};
use std::str::is_valid_utf8;
use tactics_api::attrs::simp;

// ---- Export & Arena Capacity Constants --------------------------------------------------------------

/// Maximum valid `TermId` / `LevelId` / `BVar` / `Proj` index (`2^32 - 2`), blocking `2^32 - 1`
/// `+ 1` wrap (`tcb/checker/precheck.tl` `MAX_BVAR_INDEX`).
pub const MAX_BVAR_INDEX: u32 = 4_294_967_294u32;

/// Maximum 64-bit limbs in a single `Nat` literal (`64 * 64 = 4096` bits).
/// Larger integers must be represented as `pcb::Radix` words rather than kernel `Nat` literals.
pub const MAX_NAT_LIT_LIMBS: usize = 64usize;

/// Initial power-of-two bucket capacity for level and term hash-consing tables.
pub const INITIAL_ARENA_BUCKETS: usize = 128usize;

// ---- Core Compact Handles (`TermId`, `LevelId`, `FVarId`) -------------------------------------------

/// Compact 32-bit handle to a hash-consed kernel term node in a `TermArena`.
///
/// Defined once here and re-exported by `door`. Under maximal sharing within an arena,
/// `TermId` equality coincides with structural term equality (modulo binder display names).
pub struct TermId(pub u32);

impl TermId {
    /// Constructs a `TermId` from raw 32-bit slot index `raw`.
    pub open(pub) fn from_raw(raw: u32) -> (id: TermId)
        ensures id.index() == raw
    {
        TermId(raw)
    }

    /// Returns the underlying `u32` slot index.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }

    /// Returns the underlying slot index widened to `usize`.
    pub open(pub) fn as_usize(self) -> (n: usize)
        ensures n == (self.0 as usize)
    {
        self.0 as usize
    }
}

impl Copy for TermId {
    open(pub) fn copy(&self) -> (r: TermId)
        ensures r == *self
    {
        TermId(self.0)
    }
}

impl Clone for TermId {
    open(pub) fn clone(&self) -> (c: TermId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TermId {
    open(pub) fn eq(&self, other: &TermId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([TermId::eq]);
}

impl Ord for TermId {
    open(pub) fn cmp(&self, other: &TermId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([TermId::cmp]);
    law cmp_antisym(a, b) by crush([TermId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([TermId::cmp]);
}

impl Hash for TermId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

impl Display for TermId {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        Seq::singleton(b't') ++ dec(self.0 as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('t')?;
        Display::fmt(&self.0, f)
    }
}

impl Debug for TermId {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "TermId(".view() ++ dec(self.0 as Nat) ++ Seq::singleton(b')')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("TermId(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Compact 32-bit handle to a hash-consed universe level node in a `TermArena`.
///
/// `LevelId(0)` is always `Level.zero` (`Prop`'s universe level) in every `TermArena`.
pub struct LevelId(pub u32);

impl LevelId {
    /// Reserved handle for universe level `0` (`Level.zero`).
    pub const ZERO: LevelId = LevelId(0u32);

    /// Constructs a `LevelId` from raw 32-bit slot index `raw`.
    pub open(pub) fn from_raw(raw: u32) -> (id: LevelId)
        ensures id.index() == raw
    {
        LevelId(raw)
    }

    /// Returns the underlying `u32` slot index.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }

    /// Returns the underlying slot index widened to `usize`.
    pub open(pub) fn as_usize(self) -> (n: usize)
        ensures n == (self.0 as usize)
    {
        self.0 as usize
    }

    /// Whether `self` is `LevelId::ZERO`.
    pub open(pub) fn is_zero(self) -> (z: bool)
        ensures z <==> (self.0 == 0u32)
    {
        self.0 == 0u32
    }
}

impl Copy for LevelId {
    open(pub) fn copy(&self) -> (r: LevelId)
        ensures r == *self
    {
        LevelId(self.0)
    }
}

impl Clone for LevelId {
    open(pub) fn clone(&self) -> (c: LevelId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LevelId {
    open(pub) fn eq(&self, other: &LevelId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([LevelId::eq]);
}

impl Ord for LevelId {
    open(pub) fn cmp(&self, other: &LevelId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([LevelId::cmp]);
    law cmp_antisym(a, b) by crush([LevelId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([LevelId::cmp]);
}

impl Hash for LevelId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

impl Default for LevelId {
    open(pub) fn default() -> (id: LevelId)
        ensures id == LevelId::ZERO
    {
        LevelId::ZERO
    }
}

impl Display for LevelId {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        Seq::singleton(b'u') ++ dec(self.0 as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('u')?;
        Display::fmt(&self.0, f)
    }
}

impl Debug for LevelId {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "LevelId(".view() ++ dec(self.0 as Nat) ++ Seq::singleton(b')')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("LevelId(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

/// Compact 32-bit handle identifying a local free variable in a `LocalCtx`.
///
/// Used in locally nameless tactic/typechecker terms before `debruijn::abstract_fvars` closes
/// a term into pure de Bruijn form (`has_fvar == false`) for kernel export.
pub struct FVarId(pub u32);

impl FVarId {
    /// Constructs an `FVarId` from raw 32-bit identifier `raw`.
    pub open(pub) fn from_raw(raw: u32) -> (id: FVarId)
        ensures id.index() == raw
    {
        FVarId(raw)
    }

    /// Returns the underlying `u32` identifier.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }
}

impl Copy for FVarId {
    open(pub) fn copy(&self) -> (r: FVarId)
        ensures r == *self
    {
        FVarId(self.0)
    }
}

impl Clone for FVarId {
    open(pub) fn clone(&self) -> (c: FVarId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FVarId {
    open(pub) fn eq(&self, other: &FVarId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([FVarId::eq]);
}

impl Ord for FVarId {
    open(pub) fn cmp(&self, other: &FVarId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([FVarId::cmp]);
    law cmp_antisym(a, b) by crush([FVarId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([FVarId::cmp]);
}

impl Hash for FVarId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

impl Display for FVarId {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        Seq::singleton(b'f') ++ dec(self.0 as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('f')?;
        Display::fmt(&self.0, f)
    }
}

impl Debug for FVarId {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "FVarId(".view() ++ dec(self.0 as Nat) ++ Seq::singleton(b')')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("FVarId(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

// ---- Pool Slices & Binder Info ----------------------------------------------------------------------

/// Contiguous slice `(start, len)` into `TermArena`'s universe-level argument pool.
pub struct LevelRange {
    /// Start index in `level_pool`.
    pub start: u32,
    /// Number of universe-level arguments.
    pub len: u32,
}

impl Copy for LevelRange {
    open(pub) fn copy(&self) -> (r: LevelRange)
        ensures r == *self
    {
        LevelRange { start: self.start, len: self.len }
    }
}

impl Clone for LevelRange {
    open(pub) fn clone(&self) -> (c: LevelRange)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LevelRange {
    open(pub) fn eq(&self, other: &LevelRange) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.start == other.start && self.len == other.len
    }
    law eq_spec(a, b) by crush([LevelRange::eq]);
}

/// Contiguous slice `(start, len)` into `TermArena`'s `u64` little-endian `Nat` limb pool.
pub struct LimbRange {
    /// Start index in `nat_limb_pool`.
    pub start: u32,
    /// Number of little-endian 64-bit limbs (`<= MAX_NAT_LIT_LIMBS`).
    pub len: u32,
}

impl Copy for LimbRange {
    open(pub) fn copy(&self) -> (r: LimbRange)
        ensures r == *self
    {
        LimbRange { start: self.start, len: self.len }
    }
}

impl Clone for LimbRange {
    open(pub) fn clone(&self) -> (c: LimbRange)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LimbRange {
    open(pub) fn eq(&self, other: &LimbRange) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.start == other.start && self.len == other.len
    }
    law eq_spec(a, b) by crush([LimbRange::eq]);
}

/// Contiguous UTF-8 byte slice `(start, len)` into `TermArena`'s string literal pool.
pub struct StrRange {
    /// Start byte offset in `str_lit_pool`.
    pub start: u32,
    /// Byte length of the UTF-8 string literal.
    pub len: u32,
}

impl Copy for StrRange {
    open(pub) fn copy(&self) -> (r: StrRange)
        ensures r == *self
    {
        StrRange { start: self.start, len: self.len }
    }
}

impl Clone for StrRange {
    open(pub) fn clone(&self) -> (c: StrRange)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for StrRange {
    open(pub) fn eq(&self, other: &StrRange) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.start == other.start && self.len == other.len
    }
    law eq_spec(a, b) by crush([StrRange::eq]);
}

/// Lean 4 binder annotation carried on `Lam` and `ForallE` nodes.
pub enum BinderInfo {
    /// Explicit binder `(x : A)`.
    Default,
    /// Implicit binder `{x : A}`.
    Implicit,
    /// Strict-implicit binder `{{x : A}}`.
    StrictImplicit,
    /// Typeclass instance binder `[x : A]`.
    InstImplicit,
}

impl BinderInfo {
    /// Canonical single-byte discriminant tag (`0..=3`) used by hashing and serialization.
    pub open(pub) fn tag(self) -> (b: u8)
        ensures b <= 3u8
    {
        match self {
            BinderInfo::Default => 0u8,
            BinderInfo::Implicit => 1u8,
            BinderInfo::StrictImplicit => 2u8,
            BinderInfo::InstImplicit => 3u8,
        }
    }
}

impl Copy for BinderInfo {
    open(pub) fn copy(&self) -> (r: BinderInfo)
        ensures r == *self
    {
        match self {
            BinderInfo::Default => BinderInfo::Default,
            BinderInfo::Implicit => BinderInfo::Implicit,
            BinderInfo::StrictImplicit => BinderInfo::StrictImplicit,
            BinderInfo::InstImplicit => BinderInfo::InstImplicit,
        }
    }
}

impl Clone for BinderInfo {
    open(pub) fn clone(&self) -> (c: BinderInfo)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BinderInfo {
    open(pub) fn eq(&self, other: &BinderInfo) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([BinderInfo::eq, BinderInfo::tag]);
}

impl Hash for BinderInfo {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u8(self.copy().tag())
    }
}

// ---- Universe Level & Term DAG Nodes ----------------------------------------------------------------

/// Compact `Copy` universe level node stored in `TermArena`.
pub enum LevelNode {
    /// Level `0` (`Prop`, stored exclusively at `LevelId::ZERO`).
    Zero,
    /// Successor universe `succ(inner)`.
    Succ(LevelId),
    /// Maximum universe `max(a, b)`.
    Max(LevelId, LevelId),
    /// Impredicative maximum universe `imax(a, b)` (`0` when `b == 0`).
    IMax(LevelId, LevelId),
    /// Named universe level parameter.
    Param(NameId),
}

impl Copy for LevelNode {
    open(pub) fn copy(&self) -> (r: LevelNode)
        ensures r == *self
    {
        match self {
            LevelNode::Zero => LevelNode::Zero,
            LevelNode::Succ(a) => LevelNode::Succ(a.copy()),
            LevelNode::Max(a, b) => LevelNode::Max(a.copy(), b.copy()),
            LevelNode::IMax(a, b) => LevelNode::IMax(a.copy(), b.copy()),
            LevelNode::Param(n) => LevelNode::Param(n.copy()),
        }
    }
}

impl Clone for LevelNode {
    open(pub) fn clone(&self) -> (c: LevelNode)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LevelNode {
    open(pub) fn eq(&self, other: &LevelNode) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (LevelNode::Zero, LevelNode::Zero) => true,
            (LevelNode::Succ(a), LevelNode::Succ(b)) => a.eq(b),
            (LevelNode::Max(a1, a2), LevelNode::Max(b1, b2)) => a1.eq(b1) && a2.eq(b2),
            (LevelNode::IMax(a1, a2), LevelNode::IMax(b1, b2)) => a1.eq(b1) && a2.eq(b2),
            (LevelNode::Param(a), LevelNode::Param(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([LevelNode::eq, LevelId::eq_spec, NameId::eq_spec]);
}

/// Cached O(1) metadata for a `LevelId` node.
pub struct LevelMeta {
    /// Whether any `LevelNode::Param` occurs in this level DAG.
    pub has_param: bool,
    /// Cached DAG height (`0` for `Zero` / `Param`).
    pub dag_depth: u32,
    /// Deterministic 64-bit bucket hash for level hash-consing.
    pub hash64: u64,
}

impl Copy for LevelMeta {
    open(pub) fn copy(&self) -> (r: LevelMeta)
        ensures r == *self
    {
        LevelMeta {
            has_param: self.has_param,
            dag_depth: self.dag_depth,
            hash64: self.hash64,
        }
    }
}

impl Clone for LevelMeta {
    open(pub) fn clone(&self) -> (c: LevelMeta)
        ensures c == *self
    {
        self.copy()
    }
}

/// Compact `Copy` natural-number literal payload (inline `u64` fast path, or pooled LE limbs).
pub enum NatLitData {
    /// Inline unsigned 64-bit natural number (`0 <= val < 2^64`).
    Small(u64),
    /// Multi-limb canonical little-endian natural number (`len >= 2`, top limb non-zero, `len <= 64`).
    Big(LimbRange),
}

impl Copy for NatLitData {
    open(pub) fn copy(&self) -> (r: NatLitData)
        ensures r == *self
    {
        match self {
            NatLitData::Small(v) => NatLitData::Small(*v),
            NatLitData::Big(r) => NatLitData::Big(r.copy()),
        }
    }
}

impl Clone for NatLitData {
    open(pub) fn clone(&self) -> (c: NatLitData)
        ensures c == *self
    {
        self.copy()
    }
}

/// Compact `Copy` hash-consed kernel term DAG node.
///
/// Binder display names are deliberately excluded from `Lam`, `ForallE`, and `LetE` so alpha-equivalent
/// binders share a single `TermId` and identical hashes; display names live in `BinderSideTable`.
pub enum TermNode {
    /// Bound de Bruijn index `0 <= idx <= MAX_BVAR_INDEX`.
    BVar(u32),
    /// Local free variable (present only before `debruijn::abstract_fvars` closes a term).
    FVar(FVarId),
    /// Universe sort `Sort u`.
    Sort(LevelId),
    /// Named constant applied to universe level arguments `const name.{levels}`.
    Const {
        /// Interned structured constant name (`NameTable`).
        name: NameId,
        /// Slice of universe level arguments in `TermArena`'s `level_pool`.
        levels: LevelRange,
    },
    /// Function application `fun arg`.
    App {
        /// Function subterm.
        fun: TermId,
        /// Argument subterm.
        arg: TermId,
    },
    /// Lambda abstraction `fun (_ : dom) => body` (display name in `BinderSideTable`).
    Lam {
        /// Lean binder annotation.
        bi: BinderInfo,
        /// Binder domain type.
        dom: TermId,
        /// Body with de Bruijn index `0` referring to the bound variable.
        body: TermId,
    },
    /// Dependent product `forall (_ : dom), body` (display name in `BinderSideTable`).
    ForallE {
        /// Lean binder annotation.
        bi: BinderInfo,
        /// Binder domain type.
        dom: TermId,
        /// Codomain with de Bruijn index `0` referring to the bound variable.
        body: TermId,
    },
    /// First-class `let` binding preserving linear DAG sharing (`let _ : ty := val; body`).
    LetE {
        /// Type of the bound value.
        ty: TermId,
        /// Bound value expression.
        val: TermId,
        /// Body with de Bruijn index `0` referring to the let-bound value.
        body: TermId,
    },
    /// Natural-number literal (inline `u64` or `<= 4096`-bit limb slice).
    NatLit(NatLitData),
    /// UTF-8 string literal slice in `TermArena`'s `str_lit_pool`.
    StrLit(StrRange),
    /// Structure field projection `struct_name.field_idx expr`.
    Proj {
        /// Structured name of the projected structure type.
        struct_name: NameId,
        /// Zero-based field projection index (`<= MAX_BVAR_INDEX`).
        field_idx: u32,
        /// Target structure expression.
        expr: TermId,
    },
}

impl Copy for TermNode {
    open(pub) fn copy(&self) -> (r: TermNode)
        ensures r == *self
    {
        match self {
            TermNode::BVar(i) => TermNode::BVar(*i),
            TermNode::FVar(fv) => TermNode::FVar(fv.copy()),
            TermNode::Sort(l) => TermNode::Sort(l.copy()),
            TermNode::Const { name, levels } => TermNode::Const {
                name: name.copy(),
                levels: levels.copy(),
            },
            TermNode::App { fun, arg } => TermNode::App {
                fun: fun.copy(),
                arg: arg.copy(),
            },
            TermNode::Lam { bi, dom, body } => TermNode::Lam {
                bi: bi.copy(),
                dom: dom.copy(),
                body: body.copy(),
            },
            TermNode::ForallE { bi, dom, body } => TermNode::ForallE {
                bi: bi.copy(),
                dom: dom.copy(),
                body: body.copy(),
            },
            TermNode::LetE { ty, val, body } => TermNode::LetE {
                ty: ty.copy(),
                val: val.copy(),
                body: body.copy(),
            },
            TermNode::NatLit(d) => TermNode::NatLit(d.copy()),
            TermNode::StrLit(s) => TermNode::StrLit(s.copy()),
            TermNode::Proj { struct_name, field_idx, expr } => TermNode::Proj {
                struct_name: struct_name.copy(),
                field_idx: *field_idx,
                expr: expr.copy(),
            },
        }
    }
}

impl Clone for TermNode {
    open(pub) fn clone(&self) -> (c: TermNode)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- O(1) Cached Term Metadata (`TermMeta`) ---------------------------------------------------------

/// Cached O(1) structural metadata stored alongside every `TermId` in `TermArena`.
///
/// `loose_bvar_bound` is the strict upper bound on loose de Bruijn indices in the term:
/// `loose_bvar_bound == 0` iff the term has no loose bound variables (`!has_bvar`).
pub struct TermMeta {
    /// Strict upper bound on loose de Bruijn indices (`0` iff closed / `!has_bvar`).
    pub loose_bvar_bound: u32,
    /// Whether any `TermNode::FVar` occurs anywhere in this term DAG.
    pub has_fvar: bool,
    /// Whether any `LevelNode::Param` occurs in any sort or constant universe argument in this DAG.
    pub has_level_param: bool,
    /// Cached DAG height (`0` for leaves).
    pub dag_depth: u32,
    /// Deterministic 64-bit structural bucket hash (excludes binder display names).
    pub hash64: u64,
}

impl TermMeta {
    /// O(1) predicate: whether this term contains any loose de Bruijn variable.
    pub open(pub) fn has_bvar(self) -> (b: bool)
        ensures b <==> (self.loose_bvar_bound > 0u32)
    {
        self.loose_bvar_bound > 0u32
    }

    /// O(1) predicate: whether this term contains any loose de Bruijn variable `>= depth`.
    pub open(pub) fn has_loose_bvar_ge(self, depth: u32) -> (b: bool)
        ensures b <==> (self.loose_bvar_bound > depth)
    {
        self.loose_bvar_bound > depth
    }

    /// O(1) predicate: whether this term is closed and free of local variables (`export`-ready).
    pub open(pub) fn is_export_closed(self) -> (ok: bool)
        ensures ok <==> (self.loose_bvar_bound == 0u32 && !self.has_fvar)
    {
        self.loose_bvar_bound == 0u32 && !self.has_fvar
    }
}

impl Copy for TermMeta {
    open(pub) fn copy(&self) -> (r: TermMeta)
        ensures r == *self
    {
        TermMeta {
            loose_bvar_bound: self.loose_bvar_bound,
            has_fvar: self.has_fvar,
            has_level_param: self.has_level_param,
            dag_depth: self.dag_depth,
            hash64: self.hash64,
        }
    }
}

impl Clone for TermMeta {
    open(pub) fn clone(&self) -> (c: TermMeta)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Pure Metadata Recurrences (shared by specs and `hashcons`) -------------------------------------

/// Pure saturating subtraction of `1` on `u32` (for binder scope decrement of `loose_bvar_bound`).
pub open(pub) fn dec_bound(b: u32) -> (out: u32)
    ensures (b == 0u32 ==> out == 0u32) && (b > 0u32 ==> (out as Nat) + 1 == (b as Nat))
{
    if b == 0u32 { 0u32 } else { b - 1u32 }
}

/// Pure maximum of two `u32` bounds.
pub open(pub) fn max_u32(a: u32, b: u32) -> (m: u32)
    ensures m >= a && m >= b && (m == a || m == b)
{
    if a >= b { a } else { b }
}

/// Exact O(1) loose-bvar bound computation for an `App(fun, arg)` node from child bounds.
pub open(pub) fn app_loose_bound(fun_b: u32, arg_b: u32) -> (b: u32)
    ensures b == max_u32(fun_b, arg_b)
{
    max_u32(fun_b, arg_b)
}

/// Exact O(1) loose-bvar bound computation for a `Lam` or `ForallE` node from `(dom, body)` bounds.
pub open(pub) fn binder_loose_bound(dom_b: u32, body_b: u32) -> (b: u32)
    ensures b == max_u32(dom_b, dec_bound(body_b))
{
    max_u32(dom_b, dec_bound(body_b))
}

/// Exact O(1) loose-bvar bound computation for a `LetE(ty, val, body)` node from child bounds.
pub open(pub) fn let_loose_bound(ty_b: u32, val_b: u32, body_b: u32) -> (b: u32)
    ensures b == max_u32(max_u32(ty_b, val_b), dec_bound(body_b))
{
    max_u32(max_u32(ty_b, val_b), dec_bound(body_b))
}

// ---- Side Table for Binder Display Names (`BinderSideTable`) ----------------------------------------

/// Per-arena side table storing human-readable binder display names (`NameId`) for `TermId` nodes.
///
/// Strictly excluded from structural equality, hash-consing keys, and BLAKE3 Merkle digests:
/// modifying display names never changes any `TermId` or content hash.
pub struct BinderSideTable {
    /// Parallel array indexed by `TermId.as_usize()`, holding `NameId::ANONYMOUS` for non-binders
    /// or unnamed binders.
    names: Vec<NameId>,
}

impl View for BinderSideTable {
    ghost type V = Seq<NameId>;

    ghost fn view(&self) -> Seq<NameId> {
        self.names.view()
    }
}

impl BinderSideTable {
    /// Creates an empty binder display-name side table without allocating.
    pub fn new() -> (t: BinderSideTable)
        ensures t.len() == 0usize && t.view() == Seq::empty()
    {
        BinderSideTable { names: Vec::new() }
    }

    /// Number of `TermId` slots tracked by `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.names.len()
    }

    /// Returns the display name recorded for `id`, or `NameId::ANONYMOUS` if absent.
    pub fn get(&self, id: TermId) -> (name: NameId)
        ensures (id.as_usize() < self.len()) ==> (name == self.view().index_at(id.as_usize() as Nat))
        ensures (id.as_usize() >= self.len()) ==> (name == NameId::ANONYMOUS)
    {
        if id.as_usize() < self.names.len() {
            self.names[id.as_usize()].copy()
        } else {
            NameId::ANONYMOUS
        }
    }

    /// Appends the initial display name for a newly allocated `TermId` slot.
    pub(crate) fn push_name(&mut self, name: NameId) with Alloc
        requires self.len() <= (MAX_BVAR_INDEX as usize)
        ensures self.len() == old(self).len() + 1usize
        ensures self.get(TermId::from_raw(u32::truncate(old(self).len()))) == name
    {
        self.names.push(name);
    }

    /// Updates the display name of an existing `TermId` slot (presentation only; never affects hashes).
    pub fn set(&mut self, id: TermId, name: NameId)
        requires id.as_usize() < self.len()
        ensures self.len() == old(self).len()
        ensures self.get(id) == name
    {
        self.names[id.as_usize()] = name;
    }
}

// ---- Ghost Acyclicity & Soundness Predicates for `TermArena` ----------------------------------------

/// Ghost acyclicity invariant for universe level nodes: slot `0` is `LevelNode::Zero`, and every
/// slot `i > 0` references strictly smaller level IDs and valid `NameId`s.
pub open(pub) ghost fn levels_acyclic(levels: Seq<LevelNode>, name_count: Nat) -> Prop {
    levels.len() >= 1
        && levels.index_at(0) == LevelNode::Zero
        && forall i: Nat {
            (1 <= i && i < levels.len()) ==> match levels.index_at(i) {
                LevelNode::Zero => false,
                LevelNode::Succ(a) => (a.index() as Nat) < i,
                LevelNode::Max(a, b) => (a.index() as Nat) < i && (b.index() as Nat) < i,
                LevelNode::IMax(a, b) => (a.index() as Nat) < i && (b.index() as Nat) < i,
                LevelNode::Param(n) => (n.index() as Nat) < name_count,
            }
        }
}

/// Ghost acyclicity and pool-bounds invariant for term nodes: every child `TermId` inside slot `i`
/// has `child.index() < i`, every `BVar` / `Proj` index is `<= MAX_BVAR_INDEX`, every `LevelId` /
/// `NameId` is in bounds, and every literal slice is valid.
pub open(pub) ghost fn terms_acyclic(
    terms: Seq<TermNode>,
    level_count: Nat,
    name_count: Nat,
    level_pool: Seq<LevelId>,
    nat_limbs: Seq<u64>,
    str_pool: Seq<u8>,
) -> Prop {
    forall i: Nat {
        i < terms.len() ==> match terms.index_at(i) {
            TermNode::BVar(idx) => idx <= MAX_BVAR_INDEX,
            TermNode::FVar(_) => true,
            TermNode::Sort(l) => (l.index() as Nat) < level_count,
            TermNode::Const { name, levels } => (name.index() as Nat) < name_count
                && ((levels.start as Nat) + (levels.len as Nat)) <= level_pool.len(),
            TermNode::App { fun, arg } => (fun.index() as Nat) < i && (arg.index() as Nat) < i,
            TermNode::Lam { bi: _, dom, body } => (dom.index() as Nat) < i && (body.index() as Nat) < i,
            TermNode::ForallE { bi: _, dom, body } => (dom.index() as Nat) < i && (body.index() as Nat) < i,
            TermNode::LetE { ty, val, body } => (ty.index() as Nat) < i
                && (val.index() as Nat) < i
                && (body.index() as Nat) < i,
            TermNode::NatLit(NatLitData::Small(_)) => true,
            TermNode::NatLit(NatLitData::Big(r)) => r.len >= 2u32
                && (r.len as usize) <= MAX_NAT_LIT_LIMBS
                && ((r.start as Nat) + (r.len as Nat)) <= nat_limbs.len()
                && nat_limbs.index_at(((r.start as Nat) + (r.len as Nat)) - 1) != 0u64,
            TermNode::StrLit(r) => ((r.start as Nat) + (r.len as Nat)) <= str_pool.len()
                && is_valid_utf8(str_pool.subrange(r.start as Nat, (r.start as Nat) + (r.len as Nat))),
            TermNode::Proj { struct_name, field_idx, expr } => (struct_name.index() as Nat) < name_count
                && field_idx <= MAX_BVAR_INDEX
                && (expr.index() as Nat) < i,
        }
    }
}

/// Ghost soundness of cached `TermMeta::loose_bvar_bound` and `has_fvar` at every slot `i`.
pub open(pub) ghost fn term_metas_sound(terms: Seq<TermNode>, metas: Seq<TermMeta>) -> Prop {
    terms.len() == metas.len()
        && forall i: Nat {
            i < terms.len() ==> {
                let m = metas.index_at(i);
                match terms.index_at(i) {
                    TermNode::BVar(idx) => (m.loose_bvar_bound as Nat) == (idx as Nat) + 1 && !m.has_fvar,
                    TermNode::FVar(_) => m.loose_bvar_bound == 0u32 && m.has_fvar,
                    TermNode::Sort(_) => m.loose_bvar_bound == 0u32 && !m.has_fvar,
                    TermNode::Const { name: _, levels: _ } => m.loose_bvar_bound == 0u32 && !m.has_fvar,
                    TermNode::App { fun, arg } => {
                        let mf = metas.index_at(fun.index() as Nat);
                        let ma = metas.index_at(arg.index() as Nat);
                        m.loose_bvar_bound == app_loose_bound(mf.loose_bvar_bound, ma.loose_bvar_bound)
                            && m.has_fvar == (mf.has_fvar || ma.has_fvar)
                    }
                    TermNode::Lam { bi: _, dom, body } => {
                        let md = metas.index_at(dom.index() as Nat);
                        let mb = metas.index_at(body.index() as Nat);
                        m.loose_bvar_bound == binder_loose_bound(md.loose_bvar_bound, mb.loose_bvar_bound)
                            && m.has_fvar == (md.has_fvar || mb.has_fvar)
                    }
                    TermNode::ForallE { bi: _, dom, body } => {
                        let md = metas.index_at(dom.index() as Nat);
                        let mb = metas.index_at(body.index() as Nat);
                        m.loose_bvar_bound == binder_loose_bound(md.loose_bvar_bound, mb.loose_bvar_bound)
                            && m.has_fvar == (md.has_fvar || mb.has_fvar)
                    }
                    TermNode::LetE { ty, val, body } => {
                        let mt = metas.index_at(ty.index() as Nat);
                        let mv = metas.index_at(val.index() as Nat);
                        let mb = metas.index_at(body.index() as Nat);
                        m.loose_bvar_bound == let_loose_bound(
                            mt.loose_bvar_bound,
                            mv.loose_bvar_bound,
                            mb.loose_bvar_bound,
                        )
                            && m.has_fvar == (mt.has_fvar || mv.has_fvar || mb.has_fvar)
                    }
                    TermNode::NatLit(_) => m.loose_bvar_bound == 0u32 && !m.has_fvar,
                    TermNode::StrLit(_) => m.loose_bvar_bound == 0u32 && !m.has_fvar,
                    TermNode::Proj { struct_name: _, field_idx: _, expr } => {
                        let me = metas.index_at(expr.index() as Nat);
                        m.loose_bvar_bound == me.loose_bvar_bound && m.has_fvar == me.has_fvar
                    }
                }
            }
        }
}

// ---- `TermArena` ------------------------------------------------------------------------------------

/// Maximal-sharing hash-consed binary DAG arena for kernel names, universe levels, and terms.
///
/// Private fields enforce DAG acyclicity, cached `loose_bvar_bound`/`has_fvar` soundness, and
/// side-table alignment at every module boundary.
pub struct TermArena {
    names: NameTable,
    levels: Vec<LevelNode>,
    level_metas: Vec<LevelMeta>,
    /// Power-of-two open-addressed table storing `LevelId.0` (`0` = empty bucket; `LevelId::ZERO`
    /// is returned directly without probing).
    level_buckets: Vec<u32>,
    terms: Vec<TermNode>,
    term_metas: Vec<TermMeta>,
    /// Power-of-two open-addressed table storing `TermId.0 + 1` (`0` = empty bucket).
    term_buckets: Vec<u32>,
    level_pool: Vec<LevelId>,
    nat_limb_pool: Vec<u64>,
    str_lit_pool: Vec<u8>,
    binder_names: BinderSideTable,
} invariant {
    self.levels.len() == self.level_metas.len()
        && self.levels.len() <= ((MAX_BVAR_INDEX as usize) + 1usize)
        && levels_acyclic(self.levels.view(), self.names.len() as Nat)
        && self.terms.len() == self.term_metas.len()
        && self.terms.len() == self.binder_names.len()
        && self.terms.len() <= ((MAX_BVAR_INDEX as usize) + 1usize)
        && terms_acyclic(
            self.terms.view(),
            self.levels.len() as Nat,
            self.names.len() as Nat,
            self.level_pool.view(),
            self.nat_limb_pool.view(),
            self.str_lit_pool.view(),
        )
        && term_metas_sound(self.terms.view(), self.term_metas.view())
        && (self.level_buckets.len() == 0usize || self.level_buckets.len().is_power_of_two())
        && (self.term_buckets.len() == 0usize || self.term_buckets.len().is_power_of_two())
}

impl TermArena {
    /// Creates a fresh `TermArena` initialized with `NameId::ANONYMOUS` and `LevelId::ZERO`.
    pub fn new() -> (a: TermArena) with Alloc
        ensures a.name_count() == 1usize
        ensures a.level_count() == 1usize
        ensures a.term_count() == 0usize
    {
        let mut levels = Vec::with_capacity(16usize);
        levels.push(LevelNode::Zero);
        let mut level_metas = Vec::with_capacity(16usize);
        level_metas.push(LevelMeta {
            has_param: false,
            dag_depth: 0u32,
            hash64: FxHasher::new().write_u8(0x01u8).finish(),
        });
        TermArena {
            names: NameTable::new(),
            levels,
            level_metas,
            level_buckets: Vec::<u32>::filled(INITIAL_ARENA_BUCKETS, 0u32),
            terms: Vec::new(),
            term_metas: Vec::new(),
            term_buckets: Vec::<u32>::filled(INITIAL_ARENA_BUCKETS, 0u32),
            level_pool: Vec::new(),
            nat_limb_pool: Vec::new(),
            str_lit_pool: Vec::new(),
            binder_names: BinderSideTable::new(),
        }
    }

    /// Number of interned structured names in `self` (always `>= 1`).
    pub fn name_count(&self) -> (n: usize)
        ensures n >= 1usize
    {
        self.names.len()
    }

    /// Number of interned universe levels in `self` (always `>= 1`).
    pub fn level_count(&self) -> (n: usize)
        ensures n >= 1usize
    {
        self.levels.len()
    }

    /// Number of interned kernel term DAG nodes in `self`.
    pub fn term_count(&self) -> (n: usize)
        ensures (n as Nat) <= ((MAX_BVAR_INDEX as Nat) + 1)
    {
        self.terms.len()
    }

    /// Ghost predicate: whether `range` lies within `self`'s universe-level argument pool.
    pub ghost fn valid_level_range(&self, range: LevelRange) -> bool {
        ((range.start as Nat) + (range.len as Nat)) <= self.level_pool.view().len()
    }

    /// Ghost predicate: whether `range` lies within `self`'s multi-limb `Nat` pool.
    pub ghost fn valid_limb_range(&self, range: LimbRange) -> bool {
        ((range.start as Nat) + (range.len as Nat)) <= self.nat_limb_pool.view().len()
    }

    /// Ghost predicate: whether `range` lies within `self`'s UTF-8 string literal pool.
    pub ghost fn valid_str_range(&self, range: StrRange) -> bool {
        ((range.start as Nat) + (range.len as Nat)) <= self.str_lit_pool.view().len()
    }

    /// Whether `id` is a valid `NameId` in `self`.
    pub open(pub) fn has_name(&self, id: NameId) -> (ok: bool)
        ensures ok <==> (id.as_usize() < self.name_count())
    {
        id.as_usize() < self.name_count()
    }

    /// Whether `id` is a valid `LevelId` in `self`.
    pub open(pub) fn has_level(&self, id: LevelId) -> (ok: bool)
        ensures ok <==> (id.as_usize() < self.level_count())
    {
        id.as_usize() < self.level_count()
    }

    /// Whether `id` is a valid `TermId` in `self`.
    pub open(pub) fn has_term(&self, id: TermId) -> (ok: bool)
        ensures ok <==> (id.as_usize() < self.term_count())
    {
        id.as_usize() < self.term_count()
    }

    /// Borrows the internal `NameTable` read-only.
    pub fn names(&self) -> (t: &NameTable)
        ensures t.len() == self.name_count()
    {
        &self.names
    }

    /// Interns `Name.str(parent, seg)` into `self`'s `NameTable`.
    pub fn intern_name_str(&mut self, parent: NameId, seg: &str) -> (id: NameId) with Alloc
        requires self.has_name(parent)
        requires self.name_count() <= (MAX_NAME_ID as usize)
        ensures self.has_name(id)
        ensures self.name_count() >= old(self).name_count()
        ensures self.name_count() <= old(self).name_count() + 1usize
        ensures self.term_count() == old(self).term_count()
        ensures self.level_count() == old(self).level_count()
    {
        self.names.intern_str(parent, seg)
    }

    /// Interns `Name.num(parent, value)` into `self`'s `NameTable`.
    pub fn intern_name_num(&mut self, parent: NameId, value: u64) -> (id: NameId) with Alloc
        requires self.has_name(parent)
        requires self.name_count() <= (MAX_NAME_ID as usize)
        ensures self.has_name(id)
        ensures self.name_count() >= old(self).name_count()
        ensures self.name_count() <= old(self).name_count() + 1usize
        ensures self.term_count() == old(self).term_count()
        ensures self.level_count() == old(self).level_count()
    {
        self.names.intern_num(parent, value)
    }

    /// Interns an owned structured `Name` into `self`'s `NameTable`.
    pub fn intern_name(&mut self, name: &Name) -> (id: NameId) with Alloc
        requires (self.name_count() as Nat) + (name.depth() as Nat) <= ((MAX_NAME_ID as Nat) + 1)
        ensures self.has_name(id)
        ensures self.name_count() >= old(self).name_count()
        ensures (self.name_count() as Nat) <= (old(self).name_count() as Nat) + (name.depth() as Nat)
        ensures self.term_count() == old(self).term_count()
        ensures self.level_count() == old(self).level_count()
    {
        self.names.intern_name(name)
    }

    /// Returns the `LevelNode` stored at `id`.
    pub fn level_node(&self, id: LevelId) -> (n: LevelNode)
        requires self.has_level(id)
    {
        self.levels[id.as_usize()].copy()
    }

    /// Returns the O(1) cached `LevelMeta` for `id`.
    pub fn level_meta(&self, id: LevelId) -> (m: LevelMeta)
        requires self.has_level(id)
    {
        self.level_metas[id.as_usize()].copy()
    }

    /// Returns the `TermNode` stored at `id`.
    pub fn term_node(&self, id: TermId) -> (n: TermNode)
        requires self.has_term(id)
    {
        self.terms[id.as_usize()].copy()
    }

    /// Returns the O(1) cached `TermMeta` for `id`.
    pub fn term_meta(&self, id: TermId) -> (m: TermMeta)
        requires self.has_term(id)
    {
        self.term_metas[id.as_usize()].copy()
    }

    /// O(1) strict upper bound on loose de Bruijn indices in `id` (`0` iff closed).
    pub open(pub) fn loose_bvar_bound(&self, id: TermId) -> (b: u32)
        requires self.has_term(id)
        ensures b == self.term_meta(id).loose_bvar_bound
    {
        self.term_meta(id).loose_bvar_bound
    }

    /// O(1) predicate: whether `id` contains any loose de Bruijn index (`loose_bvar_bound > 0`).
    pub open(pub) fn has_bvar(&self, id: TermId) -> (b: bool)
        requires self.has_term(id)
        ensures b <==> (self.loose_bvar_bound(id) > 0u32)
    {
        self.loose_bvar_bound(id) > 0u32
    }

    /// O(1) predicate: whether `id` contains any `TermNode::FVar`.
    pub open(pub) fn has_fvar(&self, id: TermId) -> (b: bool)
        requires self.has_term(id)
        ensures b == self.term_meta(id).has_fvar
    {
        self.term_meta(id).has_fvar
    }

    /// O(1) predicate: whether `id` mentions any universe level parameter.
    pub open(pub) fn has_level_param(&self, id: TermId) -> (b: bool)
        requires self.has_term(id)
        ensures b == self.term_meta(id).has_level_param
    {
        self.term_meta(id).has_level_param
    }

    /// O(1) cached DAG depth of `id`.
    pub open(pub) fn dag_depth(&self, id: TermId) -> (d: u32)
        requires self.has_term(id)
        ensures d == self.term_meta(id).dag_depth
    {
        self.term_meta(id).dag_depth
    }

    /// Borrows the universe-level argument slice referenced by `range`.
    pub fn level_slice(&self, range: LevelRange) -> (xs: &[LevelId])
        requires self.valid_level_range(range)
        ensures xs.len() == (range.len as usize)
    {
        let lo = range.start as usize;
        let hi = lo + (range.len as usize);
        self.level_pool.as_slice().sub_slice(lo, hi)
    }

    /// Borrows the little-endian 64-bit `Nat` limb slice referenced by `range`.
    pub fn nat_limbs(&self, range: LimbRange) -> (xs: &[u64])
        requires self.valid_limb_range(range)
        ensures xs.len() == (range.len as usize)
    {
        let lo = range.start as usize;
        let hi = lo + (range.len as usize);
        self.nat_limb_pool.as_slice().sub_slice(lo, hi)
    }

    /// Borrows the validated UTF-8 bytes of a `TermNode::StrLit` slice.
    pub fn str_lit_bytes(&self, range: StrRange) -> (bs: &[u8])
        requires self.valid_str_range(range)
        ensures bs.len() == (range.len as usize)
    {
        let lo = range.start as usize;
        let hi = lo + (range.len as usize);
        self.str_lit_pool.as_slice().sub_slice(lo, hi)
    }

    /// Returns the binder display name from the side table (never affects `TermId` or hashes).
    pub fn binder_display_name(&self, id: TermId) -> (name: NameId)
        requires self.has_term(id)
    {
        self.binder_names.get(id)
    }

    /// Updates the binder display name in the side table without changing any term node or hash.
    pub fn set_binder_display_name(&mut self, id: TermId, name: NameId)
        requires self.has_term(id) && self.has_name(name)
        ensures self.term_count() == old(self).term_count()
        ensures self.term_node(id) == old(self).term_node(id)
        ensures self.term_meta(id) == old(self).term_meta(id)
        ensures self.binder_display_name(id) == name
    {
        self.binder_names.set(id, name);
    }

    /// Rebuilds the level open-addressed bucket table at power-of-two capacity `new_cap`.
    fn rehash_level_buckets(&mut self, new_cap: usize) with Alloc
        requires self.invariant()
        requires new_cap >= INITIAL_ARENA_BUCKETS && new_cap.is_power_of_two()
        ensures self.invariant()
        ensures self.levels.len() == old(self).levels.len()
        ensures self.level_buckets.len() == new_cap
    {
        let mut new_buckets = Vec::<u32>::filled(new_cap, 0u32);
        let mask = new_cap - 1usize;
        for i in 1usize..self.levels.len()
            invariant new_buckets.len() == new_cap
        {
            let h = self.level_metas[i].hash64;
            let start = usize::truncate(h) & mask;
            for step in 0usize..new_cap
                invariant new_buckets.len() == new_cap
            {
                let slot = start.wrapping_add(step) & mask;
                if new_buckets[slot] == 0u32 {
                    new_buckets[slot] = u32::truncate(i);
                    break;
                }
            }
        }
        self.level_buckets = new_buckets;
    }

    /// Rebuilds the term open-addressed bucket table at power-of-two capacity `new_cap`.
    fn rehash_term_buckets(&mut self, new_cap: usize) with Alloc
        requires self.invariant()
        requires new_cap >= INITIAL_ARENA_BUCKETS && new_cap.is_power_of_two()
        ensures self.invariant()
        ensures self.terms.len() == old(self).terms.len()
        ensures self.term_buckets.len() == new_cap
    {
        let mut new_buckets = Vec::<u32>::filled(new_cap, 0u32);
        let mask = new_cap - 1usize;
        for i in 0usize..self.terms.len()
            invariant new_buckets.len() == new_cap
        {
            let h = self.term_metas[i].hash64;
            let start = usize::truncate(h) & mask;
            for step in 0usize..new_cap
                invariant new_buckets.len() == new_cap
            {
                let slot = start.wrapping_add(step) & mask;
                if new_buckets[slot] == 0u32 {
                    new_buckets[slot] = u32::truncate(i).wrapping_add(1u32);
                    break;
                }
            }
        }
        self.term_buckets = new_buckets;
    }

    /// Structural equality between two `TermNode`s inside `self` (comparing pooled slices by value).
    pub(crate) fn term_node_struct_eq(&self, a: &TermNode, b: &TermNode) -> (eq: bool)
        ensures true
    {
        match (a, b) {
            (TermNode::BVar(x), TermNode::BVar(y)) => *x == *y,
            (TermNode::FVar(x), TermNode::FVar(y)) => x.eq(y),
            (TermNode::Sort(x), TermNode::Sort(y)) => x.eq(y),
            (
                TermNode::Const { name: n1, levels: l1 },
                TermNode::Const { name: n2, levels: l2 },
            ) => {
                if !n1.eq(n2) || l1.len != l2.len {
                    false
                } else {
                    let lo1 = l1.start as usize;
                    let hi1 = lo1 + (l1.len as usize);
                    let lo2 = l2.start as usize;
                    let hi2 = lo2 + (l2.len as usize);
                    if hi1 <= self.level_pool.len() && hi2 <= self.level_pool.len() {
                        self.level_pool.as_slice().sub_slice(lo1, hi1)
                            .eq(self.level_pool.as_slice().sub_slice(lo2, hi2))
                    } else {
                        false
                    }
                }
            }
            (
                TermNode::App { fun: f1, arg: a1 },
                TermNode::App { fun: f2, arg: a2 },
            ) => f1.eq(f2) && a1.eq(a2),
            (
                TermNode::Lam { bi: b1, dom: d1, body: e1 },
                TermNode::Lam { bi: b2, dom: d2, body: e2 },
            ) => b1.eq(b2) && d1.eq(d2) && e1.eq(e2),
            (
                TermNode::ForallE { bi: b1, dom: d1, body: e1 },
                TermNode::ForallE { bi: b2, dom: d2, body: e2 },
            ) => b1.eq(b2) && d1.eq(d2) && e1.eq(e2),
            (
                TermNode::LetE { ty: t1, val: v1, body: e1 },
                TermNode::LetE { ty: t2, val: v2, body: e2 },
            ) => t1.eq(t2) && v1.eq(v2) && e1.eq(e2),
            (TermNode::NatLit(NatLitData::Small(x)), TermNode::NatLit(NatLitData::Small(y))) => {
                *x == *y
            }
            (TermNode::NatLit(NatLitData::Big(r1)), TermNode::NatLit(NatLitData::Big(r2))) => {
                if r1.len != r2.len {
                    false
                } else {
                    let lo1 = r1.start as usize;
                    let hi1 = lo1 + (r1.len as usize);
                    let lo2 = r2.start as usize;
                    let hi2 = lo2 + (r2.len as usize);
                    if hi1 <= self.nat_limb_pool.len() && hi2 <= self.nat_limb_pool.len() {
                        self.nat_limb_pool.as_slice().sub_slice(lo1, hi1)
                            .eq(self.nat_limb_pool.as_slice().sub_slice(lo2, hi2))
                    } else {
                        false
                    }
                }
            }
            (TermNode::StrLit(s1), TermNode::StrLit(s2)) => {
                if s1.len != s2.len {
                    false
                } else {
                    let lo1 = s1.start as usize;
                    let hi1 = lo1 + (s1.len as usize);
                    let lo2 = s2.start as usize;
                    let hi2 = lo2 + (s2.len as usize);
                    if hi1 <= self.str_lit_pool.len() && hi2 <= self.str_lit_pool.len() {
                        self.str_lit_pool.as_slice().sub_slice(lo1, hi1)
                            .eq(self.str_lit_pool.as_slice().sub_slice(lo2, hi2))
                    } else {
                        false
                    }
                }
            }
            (
                TermNode::Proj { struct_name: s1, field_idx: i1, expr: e1 },
                TermNode::Proj { struct_name: s2, field_idx: i2, expr: e2 },
            ) => s1.eq(s2) && *i1 == *i2 && e1.eq(e2),
            _ => false,
        }
    }

    /// Probes for an existing `TermNode::Const` matching `(name, levels)` without allocating pool space.
    pub(crate) fn find_const_term(
        &self,
        name: NameId,
        levels: &[LevelId],
        hash64: u64,
    ) -> (r: Option<TermId>)
        ensures match r {
            Option::Some(id) => self.has_term(id)
                && self.loose_bvar_bound(id) == 0u32
                && !self.has_fvar(id),
            Option::None => true,
        }
    {
        let cap = self.term_buckets.len();
        if cap == 0usize {
            return Option::None;
        }
        let mask = cap - 1usize;
        let start = usize::truncate(hash64) & mask;
        for step in 0usize..cap
            invariant self.term_buckets.len() == cap
        {
            let slot = start.wrapping_add(step) & mask;
            let entry = self.term_buckets[slot];
            if entry == 0u32 {
                break;
            }
            let cand = (entry - 1u32) as usize;
            if cand < self.terms.len() && self.term_metas[cand].hash64 == hash64 {
                match self.terms[cand] {
                    TermNode::Const { name: cn, levels: cr } => {
                        if cn == name && (cr.len as usize) == levels.len() {
                            if self.level_slice(cr).eq(levels) {
                                return Option::Some(TermId::from_raw(entry - 1u32));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Option::None
    }

    /// Probes for an existing canonical `TermNode::NatLit(Big(_))` matching `limbs_le` without allocating pool space.
    pub(crate) fn find_big_nat_term(&self, limbs_le: &[u64], hash64: u64) -> (r: Option<TermId>)
        ensures match r {
            Option::Some(id) => self.has_term(id)
                && self.loose_bvar_bound(id) == 0u32
                && !self.has_fvar(id)
                && !self.has_level_param(id),
            Option::None => true,
        }
    {
        let cap = self.term_buckets.len();
        if cap == 0usize {
            return Option::None;
        }
        let mask = cap - 1usize;
        let start = usize::truncate(hash64) & mask;
        for step in 0usize..cap
            invariant self.term_buckets.len() == cap
        {
            let slot = start.wrapping_add(step) & mask;
            let entry = self.term_buckets[slot];
            if entry == 0u32 {
                break;
            }
            let cand = (entry - 1u32) as usize;
            if cand < self.terms.len() && self.term_metas[cand].hash64 == hash64 {
                match self.terms[cand] {
                    TermNode::NatLit(NatLitData::Big(cr)) => {
                        if (cr.len as usize) == limbs_le.len() && self.nat_limbs(cr).eq(limbs_le) {
                            return Option::Some(TermId::from_raw(entry - 1u32));
                        }
                    }
                    _ => {}
                }
            }
        }
        Option::None
    }

    /// Probes for an existing `TermNode::StrLit` matching `bytes` without allocating pool space.
    pub(crate) fn find_str_lit_term(&self, bytes: &[u8], hash64: u64) -> (r: Option<TermId>)
        ensures match r {
            Option::Some(id) => self.has_term(id)
                && self.loose_bvar_bound(id) == 0u32
                && !self.has_fvar(id)
                && !self.has_level_param(id),
            Option::None => true,
        }
    {
        let cap = self.term_buckets.len();
        if cap == 0usize {
            return Option::None;
        }
        let mask = cap - 1usize;
        let start = usize::truncate(hash64) & mask;
        for step in 0usize..cap
            invariant self.term_buckets.len() == cap
        {
            let slot = start.wrapping_add(step) & mask;
            let entry = self.term_buckets[slot];
            if entry == 0u32 {
                break;
            }
            let cand = (entry - 1u32) as usize;
            if cand < self.terms.len() && self.term_metas[cand].hash64 == hash64 {
                match self.terms[cand] {
                    TermNode::StrLit(cr) => {
                        if (cr.len as usize) == bytes.len() && self.str_lit_bytes(cr).eq(bytes) {
                            return Option::Some(TermId::from_raw(entry - 1u32));
                        }
                    }
                    _ => {}
                }
            }
        }
        Option::None
    }

    /// Crate-internal primitive used by `term/hashcons` to intern a validated `LevelNode`.
    pub(crate) fn intern_level_raw(&mut self, node: LevelNode, meta: LevelMeta) -> (id: LevelId) with Alloc
        requires self.level_count() <= (MAX_BVAR_INDEX as usize)
        ensures self.has_level(id)
        ensures self.level_count() >= old(self).level_count()
        ensures self.level_count() <= old(self).level_count() + 1usize
        ensures self.level_node(id) == node
        ensures self.level_meta(id).has_param == meta.has_param
        ensures self.name_count() == old(self).name_count()
        ensures self.term_count() == old(self).term_count()
        ensures forall l: LevelId {
            old(self).has_level(l) ==> (self.has_level(l) && self.level_node(l) == old(self).level_node(l))
        }
    {
        if node.eq(&LevelNode::Zero) {
            return LevelId::ZERO;
        }
        let cap = self.level_buckets.len();
        if cap > 0usize {
            let mask = cap - 1usize;
            let start = usize::truncate(meta.hash64) & mask;
            for step in 0usize..cap
                invariant self.level_buckets.len() == cap
            {
                let slot = start.wrapping_add(step) & mask;
                let entry = self.level_buckets[slot];
                if entry == 0u32 {
                    break;
                }
                let cand = entry as usize;
                if cand < self.levels.len()
                    && self.level_metas[cand].hash64 == meta.hash64
                    && self.levels[cand].eq(&node)
                {
                    return LevelId::from_raw(entry);
                }
            }
        }
        if cap == 0usize {
            self.rehash_level_buckets(INITIAL_ARENA_BUCKETS);
        } else if self.levels.len() >= (cap - (cap / 4usize)) && cap <= (usize::MAX / 2usize) {
            self.rehash_level_buckets(cap * 2usize);
        }
        let new_raw = u32::narrow(self.levels.len());
        let new_id = LevelId::from_raw(new_raw);
        self.levels.push(node);
        self.level_metas.push(meta);
        let cur_cap = self.level_buckets.len();
        if cur_cap > 0usize {
            let mask = cur_cap - 1usize;
            let start = usize::truncate(meta.hash64) & mask;
            for step in 0usize..cur_cap
                invariant self.level_buckets.len() == cur_cap
            {
                let slot = start.wrapping_add(step) & mask;
                if self.level_buckets[slot] == 0u32 {
                    self.level_buckets[slot] = new_raw;
                    break;
                }
            }
        }
        new_id
    }

    /// Crate-internal primitive used by `term/hashcons` to intern a validated `TermNode`,
    /// recording `display_name` in `BinderSideTable` only if a fresh slot is allocated.
    pub(crate) fn intern_term_raw(
        &mut self,
        node: TermNode,
        meta: TermMeta,
        display_name: NameId,
    ) -> (id: TermId) with Alloc
        requires self.has_name(display_name)
        requires self.term_count() <= (MAX_BVAR_INDEX as usize)
        ensures self.has_term(id)
        ensures self.term_count() >= old(self).term_count()
        ensures self.term_count() <= old(self).term_count() + 1usize
        ensures self.level_count() == old(self).level_count()
        ensures self.name_count() == old(self).name_count()
        ensures self.term_node(id) == node
        ensures self.term_meta(id).loose_bvar_bound == meta.loose_bvar_bound
        ensures self.term_meta(id).has_fvar == meta.has_fvar
        ensures self.term_meta(id).has_level_param == meta.has_level_param
        ensures self.term_meta(id).hash64 == meta.hash64
        ensures forall t: TermId {
            old(self).has_term(t)
                ==> (self.has_term(t)
                    && self.term_node(t) == old(self).term_node(t)
                    && self.term_meta(t) == old(self).term_meta(t))
        }
    {
        let cap = self.term_buckets.len();
        if cap > 0usize {
            let mask = cap - 1usize;
            let start = usize::truncate(meta.hash64) & mask;
            for step in 0usize..cap
                invariant self.term_buckets.len() == cap
            {
                let slot = start.wrapping_add(step) & mask;
                let entry = self.term_buckets[slot];
                if entry == 0u32 {
                    break;
                }
                let cand = (entry - 1u32) as usize;
                if cand < self.terms.len()
                    && self.term_metas[cand].hash64 == meta.hash64
                    && self.term_node_struct_eq(&self.terms[cand], &node)
                {
                    return TermId::from_raw(entry - 1u32);
                }
            }
        }
        if cap == 0usize {
            self.rehash_term_buckets(INITIAL_ARENA_BUCKETS);
        } else if (self.terms.len() + 1usize) >= (cap - (cap / 4usize)) && cap <= (usize::MAX / 2usize) {
            self.rehash_term_buckets(cap * 2usize);
        }
        let new_raw = u32::narrow(self.terms.len());
        let new_id = TermId::from_raw(new_raw);
        self.terms.push(node);
        self.term_metas.push(meta);
        self.binder_names.push_name(display_name);
        let cur_cap = self.term_buckets.len();
        if cur_cap > 0usize {
            let mask = cur_cap - 1usize;
            let start = usize::truncate(meta.hash64) & mask;
            for step in 0usize..cur_cap
                invariant self.term_buckets.len() == cur_cap
            {
                let slot = start.wrapping_add(step) & mask;
                if self.term_buckets[slot] == 0u32 {
                    self.term_buckets[slot] = new_raw + 1u32;
                    break;
                }
            }
        }
        new_id
    }

    /// Crate-internal helper to append universe levels to `level_pool`.
    pub(crate) fn alloc_level_slice(&mut self, levels: &[LevelId]) -> (r: LevelRange) with Alloc
        requires forall i in 0usize..levels.len() { self.has_level(levels[i]) }
        ensures (r.len as usize) == levels.len() && self.valid_level_range(r)
    {
        let start = u32::truncate(self.level_pool.len());
        let len = u32::truncate(levels.len());
        self.level_pool.extend_from_slice(levels);
        LevelRange { start, len }
    }

    /// Crate-internal helper to append canonical non-zero-terminated little-endian `Nat` limbs.
    pub(crate) fn alloc_nat_limbs(&mut self, limbs_le: &[u64]) -> (r: LimbRange) with Alloc
        requires 2usize <= limbs_le.len() && limbs_le.len() <= MAX_NAT_LIT_LIMBS
        requires limbs_le[limbs_le.len() - 1usize] != 0u64
        ensures (r.len as usize) == limbs_le.len() && self.valid_limb_range(r)
    {
        let start = u32::truncate(self.nat_limb_pool.len());
        let len = u32::truncate(limbs_le.len());
        self.nat_limb_pool.extend_from_slice(limbs_le);
        LimbRange { start, len }
    }

    /// Crate-internal helper to append validated UTF-8 bytes to `str_lit_pool`.
    pub(crate) fn alloc_str_bytes(&mut self, s: &str) -> (r: StrRange) with Alloc
        ensures (r.len as usize) == s.len() && self.valid_str_range(r)
    {
        let start = u32::truncate(self.str_lit_pool.len());
        let len = u32::truncate(s.len());
        self.str_lit_pool.extend_from_slice(s.as_bytes());
        StrRange { start, len }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `binder_loose_bound` is `0` when the domain is closed and the body has at most `bvar 0` loose.
#[simp]
pub law binder_closes_bvar0()
    ensures binder_loose_bound(0u32, 1u32) == 0u32
    by crush([binder_loose_bound, dec_bound, max_u32]);

/// `let_loose_bound` is `0` when type and value are closed and the body binds only `bvar 0`.
#[simp]
pub law let_closes_bvar0()
    ensures let_loose_bound(0u32, 0u32, 1u32) == 0u32
    by crush([let_loose_bound, dec_bound, max_u32]);

/// Updating a binder display name in the side table leaves `TermMeta` (including `hash64` and
/// `loose_bvar_bound`) completely unchanged.
pub law side_table_preserves_meta(a: &TermArena, id: TermId)
    requires a.has_term(id)
    ensures a.has_bvar(id) <==> (a.term_meta(id).loose_bvar_bound > 0u32)
    by crush([TermArena::has_bvar, TermArena::loose_bvar_bound]);
