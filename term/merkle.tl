//! Injective BLAKE3 Merkle term, statement, and declaration-key hashing (`term/merkle.tl`).:
//!
//! - **Canonical injective encodings**: every tag byte, length prefix, component kind, and universe
//!   level parameter ordinal is domain-separated before feeding `std::tools::blake3::Hasher`.
//! - **Structured constant names stay in every key**: every `TermNode::Const(name, levels)` hashes
//!   BOTH its structured `Name` Merkle digest (hashed component-by-component, never flattened with
//!   `.`) AND its `ConstKeyBinding` (interface key, implementation key when `open`/`f::body`,
//!   or pinned/base definition hash). Consequently `Nat.add 2 3 = 6` and `Nat.mul 2 3 = 6`
//!   never collide even if given identical type/interface keys.
//! - **Binder display names are excluded**: `Lam`, `ForallE`, and `LetE` hash only `BinderInfo`
//!   (where present) and child Merkle digests, never `BinderSideTable` display names.
//! - **Linear DAG hashing**: `MerkleCache` memoizes digests per `NameId`, `LevelId`, and `TermId`
//!   so shared `let`-DAGs hash in O(|V| + |E|).
//! - **Declaration keys**: `decl_key` produces the canonical BLAKE3 declaration key across
//!   all eight Lean 4 declaration kinds so `kernel/receipts` can compare it against `learn-lean`'s
//!   checker-computed key.

use crate::arena::{
    LevelId, LevelNode, MAX_NAT_LIT_LIMBS, NatLitData, TermArena, TermId, TermNode,
};
use crate::names::{Name, NameComponent, NameId, NameNode, NamePartSpec, NameTable};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::spec::map::Map;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher, blake3_spec};
use tactics_api::attrs::simp;

// ---- Injective Domain-Separation Tags ---------------------------------------------------------------

/// Domain-separation tag for `Name.anonymous`.
pub const TAG_NAME_ANON: u8 = 0x00u8;
/// Domain-separation tag for `Name.str(parent, bytes)`.
pub const TAG_NAME_STR: u8 = 0x01u8;
/// Domain-separation tag for `Name.num(parent, u64)`.
pub const TAG_NAME_NUM: u8 = 0x02u8;

/// Domain-separation tag for `Level.zero`.
pub const TAG_LVL_ZERO: u8 = 0x10u8;
/// Domain-separation tag for `Level.succ(inner)`.
pub const TAG_LVL_SUCC: u8 = 0x11u8;
/// Domain-separation tag for `Level.max(a, b)`.
pub const TAG_LVL_MAX: u8 = 0x12u8;
/// Domain-separation tag for `Level.imax(a, b)`.
pub const TAG_LVL_IMAX: u8 = 0x13u8;
/// Domain-separation tag for a declaration-bound universe parameter (canonical ordinal `u32`).
pub const TAG_LVL_PARAM_BOUND: u8 = 0x14u8;
/// Domain-separation tag for a free universe parameter (structured name digest).
pub const TAG_LVL_PARAM_FREE: u8 = 0x15u8;

/// Domain-separation tag for `TermNode::BVar`.
pub const TAG_TERM_BVAR: u8 = 0x20u8;
/// Domain-separation tag for `TermNode::FVar` (rejected by closed `decl_key`).
pub const TAG_TERM_FVAR: u8 = 0x21u8;
/// Domain-separation tag for `TermNode::Sort`.
pub const TAG_TERM_SORT: u8 = 0x22u8;
/// Domain-separation tag for `TermNode::Const`.
pub const TAG_TERM_CONST: u8 = 0x23u8;
/// Domain-separation tag for `TermNode::App`.
pub const TAG_TERM_APP: u8 = 0x24u8;
/// Domain-separation tag for `TermNode::Lam` (binder display name excluded).
pub const TAG_TERM_LAM: u8 = 0x25u8;
/// Domain-separation tag for `TermNode::ForallE` (binder display name excluded).
pub const TAG_TERM_FORALL: u8 = 0x26u8;
/// Domain-separation tag for `TermNode::LetE` (binder display name excluded).
pub const TAG_TERM_LET: u8 = 0x27u8;
/// Domain-separation tag for `TermNode::NatLit` (canonical LE limbs).
pub const TAG_TERM_NAT: u8 = 0x28u8;
/// Domain-separation tag for `TermNode::StrLit` (UTF-8 byte slice).
pub const TAG_TERM_STR: u8 = 0x29u8;
/// Domain-separation tag for `TermNode::Proj`.
pub const TAG_TERM_PROJ: u8 = 0x2au8;

/// Domain-separation tag for a closed Tactile constant's model interface key.
pub const TAG_REF_IFACE: u8 = 0x30u8;
/// Domain-separation tag for an `open` (or `f::body`) Tactile constant's implementation key.
pub const TAG_REF_IMPL: u8 = 0x31u8;
/// Domain-separation tag for a pinned/`Init` base constant's definition hash.
pub const TAG_REF_BASE_PIN: u8 = 0x32u8;

/// Domain-separation tag for `DeclPayload::Axiom`.
pub const TAG_DECL_AXIOM: u8 = 0x40u8;
/// Domain-separation tag for `DeclPayload::Def`.
pub const TAG_DECL_DEF: u8 = 0x41u8;
/// Domain-separation tag for `DeclPayload::Thm`.
pub const TAG_DECL_THM: u8 = 0x42u8;
/// Domain-separation tag for `DeclPayload::Opaque`.
pub const TAG_DECL_OPAQUE: u8 = 0x43u8;
/// Domain-separation tag for `DeclPayload::Quot`.
pub const TAG_DECL_QUOT: u8 = 0x44u8;
/// Domain-separation tag for `DeclPayload::Induct`.
pub const TAG_DECL_INDUCT: u8 = 0x45u8;
/// Domain-separation tag for `DeclPayload::Ctor`.
pub const TAG_DECL_CTOR: u8 = 0x46u8;
/// Domain-separation tag for `DeclPayload::Rec`.
pub const TAG_DECL_REC: u8 = 0x47u8;

/// Domain-separation tag for a standalone proof statement key (`stmt_key`).
pub const TAG_STMT_KEY: u8 = 0x50u8;

// ---- Constant Binding Kinds -------------------------------------------------------------------------

/// Hash binding attached to a referenced constant alongside its structured `Name` digest.:
///
/// - closed Tactile constants contribute their model interface key (`Interface`);
/// - `open` Tactile constants in scope (and `f::body`-cited callees) contribute their implementation
///   key (`Impl`);
/// - `Init` base constants contribute their pinned definition hash (`BasePinned`).
pub enum ConstKeyBinding {
    /// Model interface key of a closed Tactile constant.
    Interface(Digest),
    /// Implementation key of an `open` Tactile constant in scope (or `f::body` dependency).
    Impl(Digest),
    /// Pinned definition hash of a `Init` base constant.
    BasePinned(Digest),
}

impl ConstKeyBinding {
    /// Canonical single-byte domain tag (`TAG_REF_*`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t == TAG_REF_IFACE || t == TAG_REF_IMPL || t == TAG_REF_BASE_PIN
    {
        match self {
            ConstKeyBinding::Interface(_) => TAG_REF_IFACE,
            ConstKeyBinding::Impl(_) => TAG_REF_IMPL,
            ConstKeyBinding::BasePinned(_) => TAG_REF_BASE_PIN,
        }
    }

    /// Underlying 32-byte BLAKE3 digest carried by `self`.
    pub open(pub) fn digest(self) -> (d: Digest)
        ensures true
    {
        match self {
            ConstKeyBinding::Interface(d) => d,
            ConstKeyBinding::Impl(d) => d,
            ConstKeyBinding::BasePinned(d) => d,
        }
    }
}

impl Copy for ConstKeyBinding {
    open(pub) fn copy(&self) -> (r: ConstKeyBinding)
        ensures r == *self
    {
        match self {
            ConstKeyBinding::Interface(d) => ConstKeyBinding::Interface(d.copy()),
            ConstKeyBinding::Impl(d) => ConstKeyBinding::Impl(d.copy()),
            ConstKeyBinding::BasePinned(d) => ConstKeyBinding::BasePinned(d.copy()),
        }
    }
}

impl Clone for ConstKeyBinding {
    open(pub) fn clone(&self) -> (c: ConstKeyBinding)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ConstKeyBinding {
    open(pub) fn eq(&self, other: &ConstKeyBinding) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag() && self.copy().digest().eq(&other.copy().digest())
    }
    law eq_spec(a, b) by crush([ConstKeyBinding::eq, ConstKeyBinding::tag, ConstKeyBinding::digest, Digest::eq_spec]);
}

/// Lookup table mapping each referenced constant's structured `Name` digest to its `ConstKeyBinding`.
pub struct ConstKeyTable {
    entries: HashMap<Digest, ConstKeyBinding>,
}

impl View for ConstKeyTable {
    ghost type V = Map<Digest, ConstKeyBinding>;

    ghost fn view(&self) -> Map<Digest, ConstKeyBinding> {
        self.entries.view()
    }
}

impl ConstKeyTable {
    /// Creates an empty `ConstKeyTable` without allocating.
    pub fn new() -> (t: ConstKeyTable)
        ensures t.len() == 0usize && t.view() == Map::empty()
    {
        ConstKeyTable { entries: HashMap::new() }
    }

    /// Number of constant bindings registered in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.entries.len()
    }

    /// Inserts or updates the `ConstKeyBinding` for the constant with structured-name digest `name_digest`.
    pub fn insert(
        &mut self,
        name_digest: Digest,
        binding: ConstKeyBinding,
    ) -> (prev: Option<ConstKeyBinding>) with Alloc
        ensures self.get(&name_digest) == Option::Some(binding)
    {
        self.entries.insert(name_digest, binding)
    }

    /// Looks up the `ConstKeyBinding` for structured-name digest `name_digest`.
    pub fn get(&self, name_digest: &Digest) -> (r: Option<ConstKeyBinding>)
        ensures match r {
            Option::Some(b) => self.view().get(*name_digest) == Option::Some(b),
            Option::None => self.view().get(*name_digest) == Option::None,
        }
    {
        match self.entries.get(name_digest) {
            Option::Some(b) => Option::Some(b.copy()),
            Option::None => Option::None,
        }
    }
}

// ---- Errors & Declaration Records -------------------------------------------------------------------

/// Error returned when Merkle hashing encounters an unexportable term or missing constant binding.
pub enum MerkleErr {
    /// A closed declaration or statement unexpectedly contained a local free variable `FVar`.
    UnexpectedFVar {
        /// Term containing the offending `FVar`.
        term: TermId,
    },
    /// A closed declaration or statement unexpectedly contained loose bound variables.
    UnclosedTerm {
        /// Term with `loose_bvar_bound > 0`.
        term: TermId,
        /// Observed loose-bvar upper bound.
        bound: u32,
    },
    /// A referenced constant had no `ConstKeyBinding` in the supplied `ConstKeyTable`.
    MissingConstBinding {
        /// Interned structured name of the unbound constant.
        name: NameId,
        /// Structured `Name` BLAKE3 digest that failed lookup.
        name_digest: Digest,
    },
    /// A `Nat` literal exceeded the `4096`-bit (`64`-limb) limit.
    NatLiteralTooLarge {
        /// Term holding the oversized literal.
        term: TermId,
    },
}

impl Copy for MerkleErr {
    open(pub) fn copy(&self) -> (r: MerkleErr)
        ensures r == *self
    {
        match self {
            MerkleErr::UnexpectedFVar { term } => MerkleErr::UnexpectedFVar { term: term.copy() },
            MerkleErr::UnclosedTerm { term, bound } => MerkleErr::UnclosedTerm {
                term: term.copy(),
                bound: *bound,
            },
            MerkleErr::MissingConstBinding { name, name_digest } => MerkleErr::MissingConstBinding {
                name: name.copy(),
                name_digest: name_digest.copy(),
            },
            MerkleErr::NatLiteralTooLarge { term } => MerkleErr::NatLiteralTooLarge {
                term: term.copy(),
            },
        }
    }
}

impl Clone for MerkleErr {
    open(pub) fn clone(&self) -> (c: MerkleErr)
        ensures c == *self
    {
        self.copy()
    }
}

/// Lean 4 definition reducibility hint (`Opaque`, `Abbrev`, or `Regular(height)`).
pub enum ReducibilityHint {
    /// Opaque definition (unfolded last).
    Opaque,
    /// Abbreviation (unfolded eagerly).
    Abbrev,
    /// Regular definition with unfolding height `u32`.
    Regular(u32),
}

impl Copy for ReducibilityHint {
    open(pub) fn copy(&self) -> (r: ReducibilityHint)
        ensures r == *self
    {
        match self {
            ReducibilityHint::Opaque => ReducibilityHint::Opaque,
            ReducibilityHint::Abbrev => ReducibilityHint::Abbrev,
            ReducibilityHint::Regular(h) => ReducibilityHint::Regular(*h),
        }
    }
}

impl Clone for ReducibilityHint {
    open(pub) fn clone(&self) -> (c: ReducibilityHint)
        ensures c == *self
    {
        self.copy()
    }
}

/// Lean 4 quotient declaration kind (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
pub enum QuotKind {
    /// Quotient type former `Quot`.
    Type,
    /// Quotient constructor `Quot.mk`.
    Ctor,
    /// Quotient eliminator `Quot.lift`.
    Lift,
    /// Quotient induction principle `Quot.ind`.
    Ind,
}

impl QuotKind {
    /// Canonical single-byte discriminant tag (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            QuotKind::Type => 0u8,
            QuotKind::Ctor => 1u8,
            QuotKind::Lift => 2u8,
            QuotKind::Ind => 3u8,
        }
    }
}

impl Copy for QuotKind {
    open(pub) fn copy(&self) -> (r: QuotKind)
        ensures r == *self
    {
        match self {
            QuotKind::Type => QuotKind::Type,
            QuotKind::Ctor => QuotKind::Ctor,
            QuotKind::Lift => QuotKind::Lift,
            QuotKind::Ind => QuotKind::Ind,
        }
    }
}

impl Clone for QuotKind {
    open(pub) fn clone(&self) -> (c: QuotKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// One constructor reduction rule of a Lean 4 recursor declaration.
pub struct RecRuleRecord {
    /// Structured constructor name.
    pub ctor: NameId,
    /// Number of constructor fields.
    pub num_fields: u32,
    /// Right-hand-side reduction term in `TermArena`.
    pub rhs: TermId,
}

impl Copy for RecRuleRecord {
    open(pub) fn copy(&self) -> (r: RecRuleRecord)
        ensures r == *self
    {
        RecRuleRecord {
            ctor: self.ctor.copy(),
            num_fields: self.num_fields,
            rhs: self.rhs.copy(),
        }
    }
}

impl Clone for RecRuleRecord {
    open(pub) fn clone(&self) -> (c: RecRuleRecord)
        ensures c == *self
    {
        self.copy()
    }
}

/// Kind-specific payload of a Lean 4 kernel declaration for canonical `decl_key` hashing.
pub enum DeclPayload {
    /// Axiom declaration (`is_unsafe` must be `false` in contracted Tactile units).
    Axiom {
        /// Whether marked unsafe (always `false` under strict policy).
        is_unsafe: bool,
    },
    /// Transparent definition with value term and reducibility hint.
    Def {
        /// Definition body term.
        val: TermId,
        /// Unfolding hint.
        hints: ReducibilityHint,
    },
    /// Proof-irrelevant theorem with proof term.
    Thm {
        /// Proof body term.
        val: TermId,
    },
    /// Opaque constant with hidden defining value.
    Opaque {
        /// Underlying value term.
        val: TermId,
    },
    /// Quotient primitive declaration.
    Quot {
        /// Which quotient primitive (`Type`, `Ctor`, `Lift`, `Ind`).
        kind: QuotKind,
    },
    /// Inductive type declaration with full structural metadata (`isRec`, `isReflexive`, `numNested`).
    Induct {
        /// Number of uniform parameters.
        num_params: u32,
        /// Number of type indices.
        num_indices: u32,
        /// All mutually defined inductive type names in canonical order.
        all: Vec<NameId>,
        /// Constructor names of this inductive type in canonical order.
        ctors: Vec<NameId>,
        /// Number of nested inductive occurrences.
        num_nested: u32,
        /// Whether recursive.
        is_rec: bool,
        /// Whether reflexive.
        is_reflexive: bool,
    },
    /// Inductive constructor declaration.
    Ctor {
        /// Owning inductive type name.
        induct: NameId,
        /// Zero-based constructor ordinal.
        cidx: u32,
        /// Number of uniform parameters.
        num_params: u32,
        /// Number of constructor fields.
        num_fields: u32,
    },
    /// Derived recursor declaration (`k`-like flag and all reduction rules included).
    Rec {
        /// All mutually defined inductive type names.
        all: Vec<NameId>,
        /// Number of uniform parameters.
        num_params: u32,
        /// Number of type indices.
        num_indices: u32,
        /// Number of motives.
        num_motives: u32,
        /// Number of minor premises.
        num_minors: u32,
        /// Constructor reduction rules in canonical order.
        rules: Vec<RecRuleRecord>,
        /// Whether `K`-like (subsingleton elimination into `Type`).
        k: bool,
    },
}

/// Complete kernel declaration header + payload hashed by `decl_key`.
pub struct DeclRecord {
    /// Structured declaration name (`NameTable`).
    pub name: NameId,
    /// Declared universe level parameter names in canonical binder order.
    pub level_params: Vec<NameId>,
    /// Closed declaration type term in `TermArena`.
    pub ty: TermId,
    /// Kind-specific body/inductive/recursor payload.
    pub payload: DeclPayload,
}

// ---- Ghost Canonical Encodings (for injectivity & determinism laws) ---------------------------------

/// Ghost little-endian 4-byte encoding of a `u32`.
pub open(pub) ghost fn enc_u32_le_spec(v: u32) -> (bs: Seq<u8>)
    ensures bs.len() == 4
{
    Seq::from([
        u8::truncate(v),
        u8::truncate(v >> 8u32),
        u8::truncate(v >> 16u32),
        u8::truncate(v >> 24u32),
    ])
}

/// Ghost little-endian 8-byte encoding of a `u64`.
pub open(pub) ghost fn enc_u64_le_spec(v: u64) -> (bs: Seq<u8>)
    ensures bs.len() == 8
{
    Seq::from([
        u8::truncate(v),
        u8::truncate(v >> 8u32),
        u8::truncate(v >> 16u32),
        u8::truncate(v >> 24u32),
        u8::truncate(v >> 32u32),
        u8::truncate(v >> 40u32),
        u8::truncate(v >> 48u32),
        u8::truncate(v >> 56u32),
    ])
}

/// Ghost canonical Merkle digest of a single structured name sequence (`Name.anonymous` through
/// root-to-leaf components), strictly preserving component boundaries and `Str` vs `Num` tags.
pub open(pub) ghost fn merkle_name_spec(parts: Seq<NamePartSpec>) -> Digest
    decreases parts.len()
{
    if parts.len() == 0 {
        blake3_spec(Seq::singleton(TAG_NAME_ANON))
    } else {
        let last = parts.len() - 1;
        let parent_d = merkle_name_spec(parts.subrange(0, last));
        match parts.index_at(last) {
            NamePartSpec::Str(seg) => blake3_spec(
                Seq::singleton(TAG_NAME_STR)
                    ++ parent_d.view()
                    ++ enc_u32_le_spec(u32::truncate(seg.len()))
                    ++ seg,
            ),
            NamePartSpec::Num(n) => blake3_spec(
                Seq::singleton(TAG_NAME_NUM) ++ parent_d.view() ++ enc_u64_le_spec(n),
            ),
        }
    }
}

/// Ghost canonical encoding of a `ConstKeyBinding` (`1 + 32 = 33` bytes).
pub open(pub) ghost fn enc_const_binding_spec(b: ConstKeyBinding) -> (bs: Seq<u8>)
    ensures bs.len() == 33
{
    Seq::singleton(b.tag()) ++ b.digest().view()
}

// ---- Memoized DAG Merkle Cache ----------------------------------------------------------------------

/// Per-arena memoization cache for BLAKE3 Merkle digests of names, levels, and terms.
///
/// Guarantees O(|V| + |E|) hashing over maximally-shared `let`-DAGs.
pub struct MerkleCache {
    name_digests: HashMap<NameId, Digest>,
    level_digests: HashMap<LevelId, Digest>,
    term_digests: HashMap<TermId, Digest>,
}

impl MerkleCache {
    /// Creates an empty `MerkleCache` without allocating.
    pub fn new() -> (c: MerkleCache)
        ensures c.cached_terms() == 0usize
    {
        MerkleCache {
            name_digests: HashMap::new(),
            level_digests: HashMap::new(),
            term_digests: HashMap::new(),
        }
    }

    /// Ghost count of cached term digests in `self`.
    pub ghost fn cached_term_count_spec(&self) -> Nat {
        self.term_digests.view().len()
    }

    /// Number of cached term digests in `self`.
    pub fn cached_terms(&self) -> (n: usize)
        ensures (n as Nat) == self.cached_term_count_spec()
    {
        self.term_digests.len()
    }

    /// Clears level and term caches (for example when switching `level_params` or `ConstKeyTable`)
    /// while retaining context-independent structured `NameId` digests.
    pub fn clear_terms_and_levels(&mut self)
        ensures self.cached_terms() == 0usize
    {
        self.level_digests.clear();
        self.term_digests.clear();
    }
}

// ---- Structured Name, Level, Term, Statement & Declaration Key Hashing ------------------------------

/// Computes the canonical BLAKE3 Merkle digest of a standalone owned structured `Name`.
pub fn hash_name(name: &Name) -> (d: Digest)
    ensures d == merkle_name_spec(name.view())
{
    let mut cur = hash_name_anon();
    let cs = name.components();
    for i in 0usize..cs.len() {
        match &cs[i] {
            NameComponent::Str(s) => {
                cur = hash_name_str_step(cur, s.as_bytes());
            }
            NameComponent::Num(n) => {
                cur = hash_name_num_step(cur, *n);
            }
        }
    }
    cur
}

/// Canonical BLAKE3 digest of `Name.anonymous`.
pub fn hash_name_anon() -> (d: Digest)
    ensures d == merkle_name_spec(Seq::empty())
{
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_NAME_ANON];
    h.update(tag.as_slice());
    h.finalize()
}

/// One structured `Name.str(parent, seg)` Merkle hashing step.
pub fn hash_name_str_step(parent_digest: Digest, seg: &[u8]) -> (d: Digest)
    ensures d == blake3_spec(
        Seq::singleton(TAG_NAME_STR)
            ++ parent_digest.view()
            ++ enc_u32_le_spec(u32::truncate(seg.len()))
            ++ seg.view(),
    )
{
    let len_u32 = u32::truncate(seg.len());
    let len_le: [u8; 4] = [
        u8::truncate(len_u32),
        u8::truncate(len_u32 >> 8u32),
        u8::truncate(len_u32 >> 16u32),
        u8::truncate(len_u32 >> 24u32),
    ];
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_NAME_STR];
    h.update(tag.as_slice());
    h.update(parent_digest.as_bytes().as_slice());
    h.update(len_le.as_slice());
    h.update(seg);
    h.finalize()
}

/// One structured `Name.num(parent, value)` Merkle hashing step.
pub fn hash_name_num_step(parent_digest: Digest, value: u64) -> (d: Digest)
    ensures d == blake3_spec(
        Seq::singleton(TAG_NAME_NUM) ++ parent_digest.view() ++ enc_u64_le_spec(value),
    )
{
    let val_le: [u8; 8] = [
        u8::truncate(value),
        u8::truncate(value >> 8u32),
        u8::truncate(value >> 16u32),
        u8::truncate(value >> 24u32),
        u8::truncate(value >> 32u32),
        u8::truncate(value >> 40u32),
        u8::truncate(value >> 48u32),
        u8::truncate(value >> 56u32),
    ];
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_NAME_NUM];
    h.update(tag.as_slice());
    h.update(parent_digest.as_bytes().as_slice());
    h.update(val_le.as_slice());
    h.finalize()
}

/// Computes and caches the canonical BLAKE3 Merkle digest of an interned `NameId`.
pub fn hash_name_id(
    table: &NameTable,
    id: NameId,
    cache: &mut MerkleCache,
) -> (d: Digest) with Alloc
    requires table.contains_id(id)
    ensures d == merkle_name_spec(table.resolve_spec(id))
    decreases id.index()
{
    match cache.name_digests.get(&id) {
        Option::Some(cached) => return cached.copy(),
        Option::None => {}
    }
    let out = match table.node(id) {
        NameNode::Anon => hash_name_anon(),
        NameNode::Str { parent, start, len } => {
            let pd = hash_name_id(table, parent, cache);
            let s = table.str_slice(start, len);
            hash_name_str_step(pd, s.as_bytes())
        }
        NameNode::Num { parent, value } => {
            let pd = hash_name_id(table, parent, cache);
            hash_name_num_step(pd, value)
        }
    };
    let _ = cache.name_digests.insert(id, out.copy());
    out
}

/// Computes and caches the canonical BLAKE3 Merkle digest of `level` relative to bound universe
/// parameters `level_params` (alpha-normalizing bound params to ordinals `0..level_params.len()`).
pub fn hash_level_id(
    arena: &TermArena,
    level: LevelId,
    level_params: &[NameId],
    cache: &mut MerkleCache,
) -> (d: Digest) with Alloc
    requires arena.has_level(level)
    requires forall i in 0usize..level_params.len() { arena.has_name(level_params[i]) }
    ensures true
    decreases level.index()
{
    match cache.level_digests.get(&level) {
        Option::Some(cached) => return cached.copy(),
        Option::None => {}
    }
    let out = match arena.level_node(level) {
        LevelNode::Zero => {
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_LVL_ZERO];
            h.update(tag.as_slice());
            h.finalize()
        }
        LevelNode::Succ(inner) => {
            let di = hash_level_id(arena, inner, level_params, cache);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_LVL_SUCC];
            h.update(tag.as_slice());
            h.update(di.as_bytes().as_slice());
            h.finalize()
        }
        LevelNode::Max(a, b) => {
            let da = hash_level_id(arena, a, level_params, cache);
            let db = hash_level_id(arena, b, level_params, cache);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_LVL_MAX];
            h.update(tag.as_slice());
            h.update(da.as_bytes().as_slice());
            h.update(db.as_bytes().as_slice());
            h.finalize()
        }
        LevelNode::IMax(a, b) => {
            let da = hash_level_id(arena, a, level_params, cache);
            let db = hash_level_id(arena, b, level_params, cache);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_LVL_IMAX];
            h.update(tag.as_slice());
            h.update(da.as_bytes().as_slice());
            h.update(db.as_bytes().as_slice());
            h.finalize()
        }
        LevelNode::Param(name) => {
            let mut bound_ord: Option<u32> = Option::None;
            for i in 0usize..level_params.len() {
                if level_params[i] == name {
                    bound_ord = Option::Some(u32::truncate(i));
                    break;
                }
            }
            match bound_ord {
                Option::Some(ord) => {
                    let mut h = Blake3Hasher::new();
                    let tag: [u8; 1] = [TAG_LVL_PARAM_BOUND];
                    h.update(tag.as_slice());
                    h.update_u32_le(ord);
                    h.finalize()
                }
                Option::None => {
                    let nd = hash_name_id(arena.names(), name, cache);
                    let mut h = Blake3Hasher::new();
                    let tag: [u8; 1] = [TAG_LVL_PARAM_FREE];
                    h.update(tag.as_slice());
                    h.update(nd.as_bytes().as_slice());
                    h.finalize()
                }
            }
        }
    };
    let _ = cache.level_digests.insert(level, out.copy());
    out
}

/// Computes and caches the canonical BLAKE3 Merkle digest of `term` in `arena`.
///
/// - Excludes all `BinderSideTable` display names.
/// - Includes BOTH each constant's structured `Name` digest AND its `ConstKeyBinding` from
///   `bindings`.
/// - When `require_closed` is `true`, rejects any `FVar` or loose `BVar` (`loose_bvar_bound > 0`).
pub fn hash_term_id(
    arena: &TermArena,
    term: TermId,
    level_params: &[NameId],
    bindings: &ConstKeyTable,
    require_closed: bool,
    cache: &mut MerkleCache,
) -> (r: Result<Digest, MerkleErr>) with Alloc
    requires arena.has_term(term)
    requires forall i in 0usize..level_params.len() { arena.has_name(level_params[i]) }
    ensures match r {
        Result::Ok(_) => !require_closed || arena.term_meta(term).is_export_closed(),
        Result::Err(_) => true,
    }
{
    if require_closed {
        if arena.has_fvar(term) {
            return Result::Err(MerkleErr::UnexpectedFVar { term });
        }
        let b = arena.loose_bvar_bound(term);
        if b > 0u32 {
            return Result::Err(MerkleErr::UnclosedTerm { term, bound: b });
        }
    }
    hash_term_memoized(arena, term, level_params, bindings, cache)
}

/// Computes the canonical proof-store statement key for a closed goal type
/// `target_ty` under universe level parameters `level_params`.
pub fn stmt_key(
    arena: &TermArena,
    level_params: &[NameId],
    target_ty: TermId,
    bindings: &ConstKeyTable,
) -> (r: Result<Digest, MerkleErr>) with Alloc
    requires arena.has_term(target_ty)
    requires forall i in 0usize..level_params.len() { arena.has_name(level_params[i]) }
    ensures match r {
        Result::Ok(_) => arena.term_meta(target_ty).is_export_closed(),
        Result::Err(_) => true,
    }
{
    let mut cache = MerkleCache::new();
    let ty_d = hash_term_id(arena, target_ty, level_params, bindings, true, &mut cache)?;
    let mut h = Blake3Hasher::new();
    let tag: [u8; 1] = [TAG_STMT_KEY];
    h.update(tag.as_slice());
    h.update_u32_le(u32::truncate(level_params.len()));
    h.update(ty_d.as_bytes().as_slice());
    Result::Ok(h.finalize())
}

/// Helper to feed a declaration header `(kind_tag, name_digest, level_param_count, ty_digest)` into `h`.
fn feed_decl_header(
    h: &mut Blake3Hasher,
    kind_tag: u8,
    name_d: &Digest,
    num_level_params: u32,
    ty_d: &Digest,
) {
    let tag: [u8; 1] = [kind_tag];
    h.update(tag.as_slice());
    h.update(name_d.as_bytes().as_slice());
    h.update_u32_le(num_level_params);
    h.update(ty_d.as_bytes().as_slice());
}

/// Helper to feed a length-prefixed list of structured `NameId` Merkle digests into `h`.
fn feed_name_list(
    arena: &TermArena,
    names: &[NameId],
    cache: &mut MerkleCache,
    h: &mut Blake3Hasher,
) with Alloc {
    h.update_u32_le(u32::truncate(names.len()));
    for i in 0usize..names.len() {
        let nid = names[i];
        let nd = if arena.has_name(nid) {
            hash_name_id(arena.names(), nid, cache)
        } else {
            hash_name_anon()
        };
        h.update(nd.as_bytes().as_slice());
    }
}

/// Computes the canonical BLAKE3 declaration key (`DeclHash`)
/// for `decl` in `arena`.
///
/// Compared directly against `learn-lean`'s checker-computed key in `kernel/receipts`
/// so any export discrepancy becomes a hard key mismatch rather than a wrong status.
pub fn decl_key(
    arena: &TermArena,
    decl: &DeclRecord,
    bindings: &ConstKeyTable,
) -> (r: Result<Digest, MerkleErr>) with Alloc
    requires arena.has_name(decl.name) && arena.has_term(decl.ty)
    requires forall i in 0usize..decl.level_params.len() { arena.has_name(decl.level_params[i]) }
    ensures match r {
        Result::Ok(_) => arena.term_meta(decl.ty).is_export_closed(),
        Result::Err(_) => true,
    }
{
    let mut cache = MerkleCache::new();
    let lp = decl.level_params.as_slice();
    let name_d = hash_name_id(arena.names(), decl.name, &mut cache);
    let ty_d = hash_term_id(arena, decl.ty, lp, bindings, true, &mut cache)?;
    let num_lp = u32::truncate(lp.len());
    let mut h = Blake3Hasher::new();
    match &decl.payload {
        DeclPayload::Axiom { is_unsafe } => {
            feed_decl_header(&mut h, TAG_DECL_AXIOM, &name_d, num_lp, &ty_d);
            let flag: [u8; 1] = [if *is_unsafe { 1u8 } else { 0u8 }];
            h.update(flag.as_slice());
        }
        DeclPayload::Def { val, hints } => {
            if !arena.has_term(*val) {
                return Result::Err(MerkleErr::UnclosedTerm { term: val.copy(), bound: 0u32 });
            }
            let val_d = hash_term_id(arena, val.copy(), lp, bindings, true, &mut cache)?;
            feed_decl_header(&mut h, TAG_DECL_DEF, &name_d, num_lp, &ty_d);
            h.update(val_d.as_bytes().as_slice());
            match hints {
                ReducibilityHint::Opaque => {
                    let ht: [u8; 1] = [0u8];
                    h.update(ht.as_slice());
                }
                ReducibilityHint::Abbrev => {
                    let ht: [u8; 1] = [1u8];
                    h.update(ht.as_slice());
                }
                ReducibilityHint::Regular(height) => {
                    let ht: [u8; 1] = [2u8];
                    h.update(ht.as_slice());
                    h.update_u32_le(*height);
                }
            }
        }
        DeclPayload::Thm { val } => {
            if !arena.has_term(*val) {
                return Result::Err(MerkleErr::UnclosedTerm { term: val.copy(), bound: 0u32 });
            }
            let val_d = hash_term_id(arena, val.copy(), lp, bindings, true, &mut cache)?;
            feed_decl_header(&mut h, TAG_DECL_THM, &name_d, num_lp, &ty_d);
            h.update(val_d.as_bytes().as_slice());
        }
        DeclPayload::Opaque { val } => {
            if !arena.has_term(*val) {
                return Result::Err(MerkleErr::UnclosedTerm { term: val.copy(), bound: 0u32 });
            }
            let val_d = hash_term_id(arena, val.copy(), lp, bindings, true, &mut cache)?;
            feed_decl_header(&mut h, TAG_DECL_OPAQUE, &name_d, num_lp, &ty_d);
            h.update(val_d.as_bytes().as_slice());
        }
        DeclPayload::Quot { kind } => {
            feed_decl_header(&mut h, TAG_DECL_QUOT, &name_d, num_lp, &ty_d);
            let kt: [u8; 1] = [kind.copy().tag()];
            h.update(kt.as_slice());
        }
        DeclPayload::Induct {
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_reflexive,
        } => {
            feed_decl_header(&mut h, TAG_DECL_INDUCT, &name_d, num_lp, &ty_d);
            h.update_u32_le(*num_params);
            h.update_u32_le(*num_indices);
            feed_name_list(arena, all.as_slice(), &mut cache, &mut h);
            feed_name_list(arena, ctors.as_slice(), &mut cache, &mut h);
            h.update_u32_le(*num_nested);
            let flags: [u8; 2] = [
                if *is_rec { 1u8 } else { 0u8 },
                if *is_reflexive { 1u8 } else { 0u8 },
            ];
            h.update(flags.as_slice());
        }
        DeclPayload::Ctor { induct, cidx, num_params, num_fields } => {
            feed_decl_header(&mut h, TAG_DECL_CTOR, &name_d, num_lp, &ty_d);
            let ind_d = if arena.has_name(*induct) {
                hash_name_id(arena.names(), induct.copy(), &mut cache)
            } else {
                hash_name_anon()
            };
            h.update(ind_d.as_bytes().as_slice());
            h.update_u32_le(*cidx);
            h.update_u32_le(*num_params);
            h.update_u32_le(*num_fields);
        }
        DeclPayload::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            feed_decl_header(&mut h, TAG_DECL_REC, &name_d, num_lp, &ty_d);
            feed_name_list(arena, all.as_slice(), &mut cache, &mut h);
            h.update_u32_le(*num_params);
            h.update_u32_le(*num_indices);
            h.update_u32_le(*num_motives);
            h.update_u32_le(*num_minors);
            h.update_u32_le(u32::truncate(rules.len()));
            for i in 0usize..rules.len() {
                let rule = rules[i];
                let ctor_d = if arena.has_name(rule.ctor) {
                    hash_name_id(arena.names(), rule.ctor, &mut cache)
                } else {
                    hash_name_anon()
                };
                if !arena.has_term(rule.rhs) {
                    return Result::Err(MerkleErr::UnclosedTerm { term: rule.rhs, bound: 0u32 });
                }
                let rhs_d = hash_term_id(arena, rule.rhs, lp, bindings, true, &mut cache)?;
                h.update(ctor_d.as_bytes().as_slice());
                h.update_u32_le(rule.num_fields);
                h.update(rhs_d.as_bytes().as_slice());
            }
            let kf: [u8; 1] = [if *k { 1u8 } else { 0u8 }];
            h.update(kf.as_slice());
        }
    }
    Result::Ok(h.finalize())
}

// ---- Private Memoized Term Hasher -------------------------------------------------------------------

fn hash_term_memoized(
    arena: &TermArena,
    term: TermId,
    level_params: &[NameId],
    bindings: &ConstKeyTable,
    cache: &mut MerkleCache,
) -> (r: Result<Digest, MerkleErr>) with Alloc
    requires arena.has_term(term)
    requires forall i in 0usize..level_params.len() { arena.has_name(level_params[i]) }
    ensures true
    decreases term.index()
{
    match cache.term_digests.get(&term) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let out = match arena.term_node(term) {
        TermNode::BVar(idx) => {
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_BVAR];
            h.update(tag.as_slice());
            h.update_u32_le(idx);
            h.finalize()
        }
        TermNode::FVar(fv) => {
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_FVAR];
            h.update(tag.as_slice());
            h.update_u32_le(fv.index());
            h.finalize()
        }
        TermNode::Sort(lvl) => {
            let ld = hash_level_id(arena, lvl, level_params, cache);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_SORT];
            h.update(tag.as_slice());
            h.update(ld.as_bytes().as_slice());
            h.finalize()
        }
        TermNode::Const { name, levels } => {
            let nd = hash_name_id(arena.names(), name, cache);
            let binding = match bindings.get(&nd) {
                Option::Some(b) => b,
                Option::None => {
                    return Result::Err(MerkleErr::MissingConstBinding {
                        name,
                        name_digest: nd,
                    });
                }
            };
            let lvls = arena.level_slice(levels);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_CONST];
            h.update(tag.as_slice());
            h.update(nd.as_bytes().as_slice());
            let btag: [u8; 1] = [binding.copy().tag()];
            h.update(btag.as_slice());
            h.update(binding.digest().as_bytes().as_slice());
            h.update_u32_le(u32::truncate(lvls.len()));
            for i in 0usize..lvls.len() {
                let ld = hash_level_id(arena, lvls[i], level_params, cache);
                h.update(ld.as_bytes().as_slice());
            }
            h.finalize()
        }
        TermNode::App { fun, arg } => {
            let df = hash_term_memoized(arena, fun, level_params, bindings, cache)?;
            let da = hash_term_memoized(arena, arg, level_params, bindings, cache)?;
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_APP];
            h.update(tag.as_slice());
            h.update(df.as_bytes().as_slice());
            h.update(da.as_bytes().as_slice());
            h.finalize()
        }
        TermNode::Lam { bi, dom, body } => {
            let dd = hash_term_memoized(arena, dom, level_params, bindings, cache)?;
            let db = hash_term_memoized(arena, body, level_params, bindings, cache)?;
            let mut h = Blake3Hasher::new();
            let hdr: [u8; 2] = [TAG_TERM_LAM, bi.tag()];
            h.update(hdr.as_slice());
            h.update(dd.as_bytes().as_slice());
            h.update(db.as_bytes().as_slice());
            h.finalize()
        }
        TermNode::ForallE { bi, dom, body } => {
            let dd = hash_term_memoized(arena, dom, level_params, bindings, cache)?;
            let db = hash_term_memoized(arena, body, level_params, bindings, cache)?;
            let mut h = Blake3Hasher::new();
            let hdr: [u8; 2] = [TAG_TERM_FORALL, bi.tag()];
            h.update(hdr.as_slice());
            h.update(dd.as_bytes().as_slice());
            h.update(db.as_bytes().as_slice());
            h.finalize()
        }
        TermNode::LetE { ty, val, body } => {
            let dt = hash_term_memoized(arena, ty, level_params, bindings, cache)?;
            let dv = hash_term_memoized(arena, val, level_params, bindings, cache)?;
            let db = hash_term_memoized(arena, body, level_params, bindings, cache)?;
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_LET];
            h.update(tag.as_slice());
            h.update(dt.as_bytes().as_slice());
            h.update(dv.as_bytes().as_slice());
            h.update(db.as_bytes().as_slice());
            h.finalize()
        }
        TermNode::NatLit(NatLitData::Small(val)) => {
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_NAT];
            h.update(tag.as_slice());
            if val == 0u64 {
                h.update_u32_le(0u32);
            } else {
                h.update_u32_le(1u32);
                h.update_u64_le(val);
            }
            h.finalize()
        }
        TermNode::NatLit(NatLitData::Big(range)) => {
            if (range.len as usize) > MAX_NAT_LIT_LIMBS {
                return Result::Err(MerkleErr::NatLiteralTooLarge { term });
            }
            let limbs = arena.nat_limbs(range);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_NAT];
            h.update(tag.as_slice());
            h.update_u32_le(range.len);
            for i in 0usize..limbs.len() {
                h.update_u64_le(limbs[i]);
            }
            h.finalize()
        }
        TermNode::StrLit(range) => {
            let bs = arena.str_lit_bytes(range);
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_STR];
            h.update(tag.as_slice());
            h.update_u32_le(range.len);
            h.update(bs);
            h.finalize()
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let sd = hash_name_id(arena.names(), struct_name, cache);
            let ed = hash_term_memoized(arena, expr, level_params, bindings, cache)?;
            let mut h = Blake3Hasher::new();
            let tag: [u8; 1] = [TAG_TERM_PROJ];
            h.update(tag.as_slice());
            h.update(sd.as_bytes().as_slice());
            h.update_u32_le(field_idx);
            h.update(ed.as_bytes().as_slice());
            h.finalize()
        }
    };
    let _ = cache.term_digests.insert(term, out.copy());
    Result::Ok(out)
}

// ---- Injectivity & Soundness Laws -------------------------------------------------------------------

/// The three `ConstKeyBinding` variants carry pairwise distinct domain-separation tags.
#[simp]
pub law const_binding_tags_distinct(a: Digest, b: Digest)
    ensures ConstKeyBinding::Interface(a).tag() != ConstKeyBinding::Impl(b).tag()
        && ConstKeyBinding::Interface(a).tag() != ConstKeyBinding::BasePinned(b).tag()
        && ConstKeyBinding::Impl(a).tag() != ConstKeyBinding::BasePinned(b).tag()
    by crush([ConstKeyBinding::tag]);

/// Changing `ConstKeyBinding` kind changes the canonical 33-byte binding encoding even for equal
/// underlying digests.
pub law const_binding_encoding_injective_kind(d: Digest)
    ensures enc_const_binding_spec(ConstKeyBinding::Interface(d))
            != enc_const_binding_spec(ConstKeyBinding::Impl(d))
        && enc_const_binding_spec(ConstKeyBinding::Interface(d))
            != enc_const_binding_spec(ConstKeyBinding::BasePinned(d))
    by crush([enc_const_binding_spec, ConstKeyBinding::tag]);

/// Structured `Name` Merkle hashing is purely deterministic over `Name::view()`.
pub law merkle_name_deterministic(a: &Name, b: &Name)
    requires a.view() == b.view()
    ensures hash_name(a) == hash_name(b)
    by crush([hash_name::body]);
