//! Mixed-mode `ir::Dialect`, quoting containers (`Tree`, `Radix`, `BitSet`), Core exec mirrors,
//! and the Core executable dialect `CoreDX` (`ir/dialect.tl`).
//!
//! Implements the L5 `ir` dialect layer:
//! - `Tree<K, V>`, `Radix<V>`, and `BitSet` — hand-written exec containers annotated with
//!   `#[derive(Quote)]` + `#[quote_of(..)]` that quote directly to balanced `pcb::tree::Tree`,
//!   16-way `pcb::radix::Radix`, and packed `Nat` bitset literals under the kernel data rules.
//! - Exec mirrors of `pcb`'s scalar, value, token, type-shape, surface-tag, prim-key, and CoreOp
//!   inductives (`ExternId`, `OpKey`, `ExtRef`, `ClauseName`, `SpecSpan`, `Pt`, `TrapCode`, `W`,
//!   `Sg`, `Bin`, `CmpRel`, `TyIx`, `TyShape`, `TokPrim`, `ByteCell`, `OptVal`, `Tok`, `Val`,
//!   `PrimKey`, `SurfTag`, `CoreOp`, `Tagged`), each checked shape-for-shape against its `pcb`
//!   ghost counterpart via `#[derive(Quote)]` + `#[quote_of(pcb::..)]`.
//! - Mixed-mode `pub trait Dialect: pcb::dialect::Dialect` linking each
//!   exec mirror associated type (`ValX`, `OpX`, `TyX`, `SpecX`) to its ghost counterpart via
//!   `door::api::Quote<G = Self::..>`.
//! - Concrete Core exec dialect `CoreDX` (implementing `pcb::dialect::Dialect`, `DialectReq`,
//!   `DialectBoundary`, `Composes`, and `ir::dialect::Dialect`), plus `impl<Wo, X> Dialect for
//!   CoreD<Wo, X>` so parameterized Core passes use the same exec arena mirrors.

use crate::fun::FunSpec;
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use pcb::blk::syntax::{ExternId as GhostExternId, Fun as GhostFun};
use pcb::check::{
    Composes, DialectBoundary, MachIface as GhostMachIface, composes_of_realizable_det,
};
use pcb::corelang::dialect::{
    CoreD, core_ext_call, core_fn_target, core_key, core_step_op, core_test,
};
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::ops::Tagged as GhostTagged;
use pcb::corelang::trace::{CoreTrace, Oracle};
use pcb::corelang::types::TyIx as GhostTyIx;
use pcb::corelang::val::Val as GhostVal;
use pcb::dialect::{Dialect as GhostDialect, DialectReq, FunId as GhostFunId, Step};
use pcb::spec::{FunSpec as GhostFunSpec, eval_pre_clauses};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use std::mem::replace;
use tactics_api::attrs::simp;

pub use door::types::FunId;
pub use lang::trap::TrapKind;

// ---- Quoting Containers (`Tree<K, V>`, `Radix<V>`, `BitSet`) -------------------------------------

/// Ghost predicate asserting that `(K, V)` entries are strictly sorted in ascending key order,
/// guaranteeing duplicate-free balanced BST quoting to `pcb::tree::Tree<K::G, V::G>`.
pub open(pub) ghost fn tree_entries_sorted<K: Ord, V>(entries: Seq<(K, V)>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < entries.len()) ==> entries.index_at(i).0 < entries.index_at(j).0
    }
}

/// Ghost association lookup over a sequence of `(K, V)` pairs returning the first matching value.
pub open(pub) ghost fn tree_lookup_spec<K: Eq, V>(entries: Seq<(K, V)>, key: K) -> Option<V>
    decreases entries.len()
{
    if entries.len() == 0 {
        Option::None
    } else if entries.index_at(0).0 == key {
        Option::Some(entries.index_at(0).1)
    } else {
        tree_lookup_spec(entries.subrange(1, entries.len()), key)
    }
}

/// Executable sorted association map quoting directly to a balanced `pcb::tree::Tree<K::G, V::G>`
/// literal under the kernel data rules.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::tree::Tree)]
pub struct Tree<K, V> {
    /// Sorted `(key, value)` entries in strictly ascending key order.
    pub entries: Vec<(K, V)>,
}

impl<K, V> View for Tree<K, V> {
    ghost type V = Seq<(K, V)>;

    open(pub) ghost fn view(&self) -> Seq<(K, V)> {
        self.entries.view()
    }
}

impl<K, V> Drop for Tree<K, V> {
    effect E = Alloc + K::Drop + V::Drop;

    fn drop(self) with Alloc + K::Drop + V::Drop {
        let Tree { entries } = self;
        let _ = entries;
    }
}

impl<K, V> Default for Tree<K, V> {
    fn default() -> (t: Tree<K, V>)
        ensures t.len() == 0usize && t.view() == Seq::empty()
    {
        Tree::new()
    }
}

impl<K, V> Tree<K, V> {
    /// Creates an empty `Tree<K, V>` without allocating.
    pub fn new() -> (t: Tree<K, V>)
        ensures t.len() == 0usize && t.view() == Seq::empty()
    {
        Tree { entries: Vec::new() }
    }

    /// Number of key-value entries stored in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.entries.len()
    }

    /// Whether `self` holds zero entries.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.entries.len() == 0usize
    }

    /// Borrows all `(K, V)` entries in ascending key order.
    pub fn as_slice(&self) -> (s: &[(K, V)])
        ensures s.view() == self.view()
    {
        self.entries.as_slice()
    }
}

impl<K: Ord, V> Tree<K, V> {
    /// Wraps an already strictly-sorted `Vec<(K, V)>` as a `Tree<K, V>`.
    pub fn from_sorted(entries: Vec<(K, V)>) -> (t: Tree<K, V>)
        requires tree_entries_sorted(entries.view())
        ensures t.view() == entries.view() && tree_entries_sorted(t.view())
    {
        Tree { entries }
    }

    /// Binary-search lookup of `key` in `self`, returning `Option::Some(&val)` when present.
    pub fn get(&self, key: &K) -> (r: Option<&V>)
        requires tree_entries_sorted(self.view())
        ensures match r {
            Option::Some(v) => tree_lookup_spec(self.view(), *key) == Option::Some(*v),
            Option::None => tree_lookup_spec(self.view(), *key) == Option::None,
        }
    {
        let entries = self.entries.as_slice();
        let mut lo: usize = 0usize;
        let mut hi: usize = entries.len();
        while lo < hi
            invariant lo <= hi && hi <= entries.len()
            invariant forall i in 0usize..lo { entries[i].0 < *key }
            invariant forall j in hi..entries.len() { *key < entries[j].0 }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match entries[mid].0.cmp(key) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Option::Some(&entries[mid].1),
            }
        }
        Option::None
    }

    /// Whether `key` is present in `self`.
    pub fn contains_key(&self, key: &K) -> (present: bool)
        requires tree_entries_sorted(self.view())
        ensures present <==> self.get(key).is_some()
    {
        self.get(key).is_some()
    }

    /// Inserts or replaces `(key, val)` while preserving strictly ascending key order, returning
    /// the previously bound value if `key` already existed.
    pub fn insert(&mut self, key: K, val: V) -> (prev: Option<V>) with Alloc + K::Drop
        requires tree_entries_sorted(self.view())
        ensures tree_entries_sorted(self.view())
        ensures tree_lookup_spec(self.view(), key) == Option::Some(val)
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant lo <= hi && hi <= self.entries.len()
            invariant forall i in 0usize..lo { self.entries[i].0 < key }
            invariant forall j in hi..self.entries.len() { key < self.entries[j].0 }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.entries[mid].0.cmp(&key) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    let _ = key;
                    let old_val = self.entries.update(mid, |entry| replace(&mut entry.1, val));
                    return Option::Some(old_val);
                }
            }
        }
        self.entries.insert(lo, (key, val));
        Option::None
    }

    /// Removes `key` from `self` while preserving strictly ascending key order, returning its
    /// bound value if present.
    pub fn remove(&mut self, key: &K) -> (removed: Option<V>) with Alloc + K::Drop
        requires tree_entries_sorted(self.view())
        ensures tree_entries_sorted(self.view())
        ensures tree_lookup_spec(self.view(), *key) == Option::None
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant lo <= hi && hi <= self.entries.len()
            invariant forall i in 0usize..lo { self.entries[i].0 < *key }
            invariant forall j in hi..self.entries.len() { *key < self.entries[j].0 }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.entries[mid].0.cmp(key) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    let (old_key, old_val) = self.entries.remove(mid);
                    let _ = old_key;
                    return Option::Some(old_val);
                }
            }
        }
        Option::None
    }
}

/// Executable dense 0..n indexed table quoting directly to a 16-way `pcb::radix::Radix<V::G>`
/// literal under the kernel data rules.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::radix::Radix)]
pub struct Radix<V> {
    /// Dense slot elements indexed `0 .. slots.len()`.
    pub slots: Vec<V>,
}

impl<V> View for Radix<V> {
    ghost type V = Seq<V>;

    open(pub) ghost fn view(&self) -> Seq<V> {
        self.slots.view()
    }
}

impl<V> Drop for Radix<V> {
    effect E = Alloc + V::Drop;

    fn drop(self) with Alloc + V::Drop {
        let Radix { slots } = self;
        let _ = slots;
    }
}

impl<V> Default for Radix<V> {
    fn default() -> (r: Radix<V>)
        ensures r.len() == 0usize && r.view() == Seq::empty()
    {
        Radix::new()
    }
}

impl<V> Radix<V> {
    /// Creates an empty `Radix<V>` without allocating.
    pub fn new() -> (r: Radix<V>)
        ensures r.len() == 0usize && r.view() == Seq::empty()
    {
        Radix { slots: Vec::new() }
    }

    /// Wraps dense `slots: Vec<V>` directly as a `Radix<V>`.
    pub fn from_vec(slots: Vec<V>) -> (r: Radix<V>)
        ensures r.view() == slots.view()
    {
        Radix { slots }
    }

    /// Number of dense slots stored in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.slots.len()
    }

    /// Whether `self` holds zero slots.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.slots.len() == 0usize
    }

    /// Borrows all dense slots as a slice `&[V]`.
    pub fn as_slice(&self) -> (s: &[V])
        ensures s.view() == self.view()
    {
        self.slots.as_slice()
    }

    /// Looks up slot `idx`, returning `Option::Some(&self[idx])` when `idx < self.len()`.
    pub fn get(&self, idx: usize) -> (r: Option<&V>)
        ensures match r {
            Option::Some(v) => idx < self.len() && *v == self.view()[idx as Nat],
            Option::None => idx >= self.len(),
        }
    {
        self.slots.get(idx)
    }

    /// Appends `val` at the next dense index and returns that index.
    pub fn push(&mut self, val: V) -> (idx: usize) with Alloc
        ensures idx == old(self).len()
        ensures self.view() == old(self).view().push(val)
    {
        let idx = self.slots.len();
        self.slots.push(val);
        idx
    }

    /// Replaces slot `idx < self.len()` with `val`, returning the prior slot value.
    pub fn set(&mut self, idx: usize, val: V) -> (prev: V)
        requires idx < self.len()
        ensures prev == old(self).view()[idx as Nat]
        ensures self.len() == old(self).len()
        ensures self.view()[idx as Nat] == val
    {
        self.slots.update(idx, |slot| replace(slot, val))
    }
}

/// Ghost interpretation of little-endian 64-bit `limbs` as an exact packed `Nat` bitset.
pub open(pub) ghost fn bitset_limbs_to_nat(limbs: Seq<u64>) -> Nat
    decreases limbs.len()
{
    if limbs.len() == 0 {
        0
    } else {
        (limbs.index_at(0) as Nat)
            + (18446744073709551616 * bitset_limbs_to_nat(limbs.subrange(1, limbs.len())))
    }
}

/// Packed little-endian bitset quoting to a masked `Nat` literal under the kernel data rules.
///
/// Backs `FunSpec.linear`, `MachIface.callee_saved`, `MachIface.footprint`, `CallMap.saved_set`,
/// `RegionFacts`, `LiveSet`, and `InlineSite.dead_mask` without capping slot/type indices at 64.
#[derive(Clone, Eq, Quote)]
#[quote_of(lang::ghost_num::Nat)]
pub struct BitSet {
    /// Little-endian 64-bit words (`limbs[k]` covers bits `[64*k, 64*(k+1))`).
    pub limbs: Vec<u64>,
}

impl View for BitSet {
    ghost type V = Nat;

    open(pub) ghost fn view(&self) -> Nat {
        bitset_limbs_to_nat(self.limbs.view())
    }
}

impl Drop for BitSet {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BitSet { limbs } = self;
        let _ = limbs;
    }
}

impl Default for BitSet {
    fn default() -> (bs: BitSet)
        ensures bs.view() == 0
    {
        BitSet::empty()
    }
}

impl BitSet {
    /// Creates an empty all-zero `BitSet` without allocating.
    pub fn empty() -> (bs: BitSet)
        ensures bs.view() == 0 && bs.limbs.len() == 0usize
    {
        BitSet { limbs: Vec::new() }
    }

    /// Creates a single-limb `BitSet` from a 64-bit mask `word`.
    pub fn from_u64(word: u64) -> (bs: BitSet) with Alloc
        ensures bs.view() == (word as Nat)
    {
        if word == 0u64 {
            BitSet::empty()
        } else {
            BitSet { limbs: Vec::from([word]) }
        }
    }

    /// Whether bit `bit` is set in `self`.
    pub fn test(&self, bit: u32) -> (is_set: bool)
        ensures is_set <==> ((self.view() / 2.pow(bit as Nat)) % 2 == 1)
    {
        let word_idx = (bit / 64u32) as usize;
        let bit_off = bit % 64u32;
        match self.limbs.get(word_idx) {
            Option::Some(w) => ((*w >> bit_off) & 1u64) != 0u64,
            Option::None => false,
        }
    }

    /// Sets bit `bit` to `1`, growing `self.limbs` if needed.
    pub fn set(&mut self, bit: u32) with Alloc
        ensures self.test(bit)
    {
        let word_idx = (bit / 64u32) as usize;
        let bit_off = bit % 64u32;
        let mask = 1u64 << bit_off;
        if word_idx >= self.limbs.len() {
            self.limbs.resize(word_idx + 1usize, 0u64);
        }
        self.limbs.update(word_idx, |w| {
            *w |= mask;
        });
    }

    /// Clears bit `bit` to `0`.
    pub fn clear(&mut self, bit: u32)
        ensures !self.test(bit)
    {
        let word_idx = (bit / 64u32) as usize;
        if word_idx < self.limbs.len() {
            let bit_off = bit % 64u32;
            let mask = !(1u64 << bit_off);
            self.limbs.update(word_idx, |w| {
                *w &= mask;
            });
        }
    }

    /// Returns the bitwise union (`self | other`) as a fresh `BitSet`.
    pub fn union(&self, other: &BitSet) -> (u: BitSet) with Alloc
        ensures forall b: u32 { u.test(b) <==> (self.test(b) || other.test(b)) }
    {
        let a_len = self.limbs.len();
        let b_len = other.limbs.len();
        let max_len = if a_len >= b_len { a_len } else { b_len };
        let mut limbs: Vec<u64> = Vec::with_capacity(max_len);
        for i in 0usize..max_len
            invariant limbs.len() == i
            invariant forall k in 0usize..i {
                let wa = if k < a_len { self.limbs[k] } else { 0u64 };
                let wb = if k < b_len { other.limbs[k] } else { 0u64 };
                limbs[k] == (wa | wb)
            }
        {
            let wa = if i < a_len { self.limbs[i] } else { 0u64 };
            let wb = if i < b_len { other.limbs[i] } else { 0u64 };
            limbs.push(wa | wb);
        }
        BitSet { limbs }
    }

    /// Whether every bit in `self` is zero.
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.view() == 0)
    {
        let limbs = self.limbs.as_slice();
        for i in 0usize..limbs.len()
            invariant forall j in 0usize..i { limbs[j] == 0u64 }
        {
            if limbs[i] != 0u64 {
                return false;
            }
        }
        true
    }
}

// ---- Scalar & Identifier Exec Mirrors (`pcb/blk/syntax.tl`, `pcb/dialect.tl`, `pcb/spec.tl`) --------

/// Executable mirror of `pcb::blk::syntax::ExternId(u64)`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::blk::syntax::ExternId)]
pub struct ExternId(pub u64);

impl ExternId {
    /// Constructs an `ExternId` from raw 64-bit symbol digest `raw`.
    pub open(pub) fn from_raw(raw: u64) -> (id: ExternId)
        ensures id.0 == raw
    {
        ExternId(raw)
    }

    /// Extracts the underlying 64-bit extern symbol digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }
}

/// Executable mirror of `pcb::corelang::ext::OpKey(u64)`.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::ext::OpKey)]
pub struct OpKey(pub u64);

impl OpKey {
    /// Constructs an `OpKey` from raw 64-bit extension definition digest `raw`.
    pub open(pub) fn from_raw(raw: u64) -> (k: OpKey)
        ensures k.0 == raw
    {
        OpKey(raw)
    }

    /// Extracts the underlying 64-bit extension definition digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }
}

/// Executable mirror of `pcb::corelang::ext::ExtRef(u64)` (extern answer, spec helper, or side predicate).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::ext::ExtRef)]
pub struct ExtRef(pub u64);

impl ExtRef {
    /// Constructs an `ExtRef` from raw 64-bit kernel constant digest `raw`.
    pub open(pub) fn from_raw(raw: u64) -> (r: ExtRef)
        ensures r.0 == raw
    {
        ExtRef(raw)
    }

    /// Extracts the underlying 64-bit kernel constant digest.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }
}

/// Executable mirror of `pcb::spec::Name(u64)` for interned contract and loop-invariant labels.
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::spec::Name)]
pub struct ClauseName(pub u64);

impl ClauseName {
    /// Constructs a `ClauseName` from raw 64-bit interned label ID `raw`.
    pub open(pub) fn from_raw(raw: u64) -> (n: ClauseName)
        ensures n.0 == raw
    {
        ClauseName(raw)
    }

    /// Extracts the underlying 64-bit interned label ID.
    pub open(pub) fn raw(self) -> (w: u64)
        ensures w == self.0
    {
        self.0
    }
}

/// Executable mirror of `pcb::spec::Span` (source span metadata on contract clauses).
#[derive(Copy, Clone, Eq, Ord, Hash, Default, Quote)]
#[quote_of(pcb::spec::Span)]
pub struct SpecSpan {
    /// Source file index.
    pub file: u32,
    /// Byte start offset in `file`.
    pub lo: u32,
    /// Byte end offset in `file`.
    pub hi: u32,
}

impl SpecSpan {
    /// Constructs a `SpecSpan` covering byte range `[lo, hi)` of `file`.
    pub open(pub) fn new(file: u32, lo: u32, hi: u32) -> (s: SpecSpan)
        ensures s.file == file && s.lo == lo && s.hi == hi
    {
        SpecSpan { file, lo, hi }
    }
}

/// Executable mirror of `pcb::blk::syntax::Pt`: intra-function program point.
#[derive(Copy, Clone, Eq, Ord, Hash, Default, Quote)]
#[quote_of(pcb::blk::syntax::Pt)]
pub struct Pt {
    /// Block identifier in `FunArena.blocks`.
    pub blk: u32,
    /// Zero-based instruction index within `blk.body` (or `blk.body.len()` for `blk.term`).
    pub at: u32,
}

impl Pt {
    /// Constructs program point `(blk, at)`.
    pub open(pub) fn new(blk: u32, at: u32) -> (pt: Pt)
        ensures pt.blk == blk && pt.at == at
    {
        Pt { blk, at }
    }

    /// Packs `(blk, at)` into `(blk << 32) | at`, matching `pcb::sim::witness::pack_pt` for
    /// `SimWitness.calls` tree keys.
    pub open(pub) fn pack(self) -> (k: u64)
        ensures k == (((self.blk as u64) << 32u32) | (self.at as u64))
    {
        ((self.blk as u64) << 32u32) | (self.at as u64)
    }

    /// Unpacks a 64-bit key produced by `Pt::pack` back into `Pt { blk, at }`.
    pub open(pub) fn unpack(raw: u64) -> (pt: Pt)
        ensures pt.blk == u32::truncate(raw >> 32u32) && pt.at == u32::truncate(raw)
    {
        Pt {
            blk: u32::truncate(raw >> 32u32),
            at: u32::truncate(raw),
        }
    }
}

/// Executable mirror of `pcb::dialect::TrapCode`.
#[derive(Copy, Clone, Eq, Hash, Quote)]
#[quote_of(pcb::dialect::TrapCode)]
pub struct TrapCode {
    /// Trap classification shared with `lang::trap::TrapKind`.
    pub kind: TrapKind,
    /// Stable identifier of the function containing the trapping site.
    pub fun: FunId,
    /// Numbered site index in `FunArena.sites`.
    pub site: u32,
}

impl TrapCode {
    /// Constructs a located `TrapCode` from `(kind, fun, site)`.
    pub open(pub) fn new(kind: TrapKind, fun: FunId, site: u32) -> (tc: TrapCode)
        ensures tc.kind == kind && tc.fun == fun && tc.site == site
    {
        TrapCode { kind, fun, site }
    }
}

// ---- Core Value, Type-Shape, Token, Tag, and Operation Mirrors (`pcb/corelang`) ---------------------

/// Executable mirror of `pcb::corelang::val::W` (machine word widths `8`/`16`/`32`/`64`).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::val::W)]
pub enum W {
    /// 8-bit signless machine word.
    W8,
    /// 16-bit signless machine word.
    W16,
    /// 32-bit signless machine word.
    W32,
    /// 64-bit signless machine word.
    W64,
}

impl W {
    /// Bit width `8`, `16`, `32`, or `64`.
    pub open(pub) fn bits(self) -> (b: u32)
        ensures b == 8u32 || b == 16u32 || b == 32u32 || b == 64u32
    {
        match self {
            W::W8 => 8u32,
            W::W16 => 16u32,
            W::W32 => 32u32,
            W::W64 => 64u32,
        }
    }

    /// Byte width `1`, `2`, `4`, or `8`.
    pub open(pub) fn bytes(self) -> (n: u32)
        ensures n * 8u32 == self.bits()
    {
        match self {
            W::W8 => 1u32,
            W::W16 => 2u32,
            W::W32 => 4u32,
            W::W64 => 8u32,
        }
    }

    /// Decimal width suffix printed in Core text mnemonics (`"8"`, `"16"`, `"32"`, `"64"`).
    pub open(pub) fn width_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            W::W8 => "8",
            W::W16 => "16",
            W::W32 => "32",
            W::W64 => "64",
        }
    }
}

/// Executable mirror of `pcb::corelang::val::Sg` (unsigned vs two's-complement signed interpretation).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::val::Sg)]
pub enum Sg {
    /// Unsigned `[0, 2^w)`.
    U,
    /// Two's-complement signed `[-2^(w - 1), 2^(w - 1))`.
    S,
}

impl Sg {
    /// Signedness prefix printed in Core text mnemonics (`"u"` or `"i"`).
    pub open(pub) fn prefix_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            Sg::U => "u",
            Sg::S => "i",
        }
    }
}

/// Executable mirror of `pcb::corelang::val::Bin` (binary word arithmetic, bitwise, and shift ops).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::val::Bin)]
pub enum Bin {
    /// Addition (`add`).
    Add,
    /// Subtraction (`sub`).
    Sub,
    /// Multiplication (`mul`).
    Mul,
    /// Truncating-toward-zero division (`div`).
    Div,
    /// Truncating-toward-zero remainder (`rem`).
    Rem,
    /// Bitwise conjunction (`and`).
    And,
    /// Bitwise inclusive disjunction (`or`).
    Or,
    /// Bitwise exclusive disjunction (`xor`).
    Xor,
    /// Left shift (`shl`).
    Shl,
    /// Logical or arithmetic right shift (`shr`).
    Shr,
}

impl Bin {
    /// Canonical lowercase Core text operation stem (`"add"` .. `"shr"`).
    pub open(pub) fn mnemonic(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            Bin::Add => "add",
            Bin::Sub => "sub",
            Bin::Mul => "mul",
            Bin::Div => "div",
            Bin::Rem => "rem",
            Bin::And => "and",
            Bin::Or => "or",
            Bin::Xor => "xor",
            Bin::Shl => "shl",
            Bin::Shr => "shr",
        }
    }

    /// Whether wrapping evaluation of `self` depends on signedness (`Div`, `Rem`, `Shr`).
    pub open(pub) fn is_signed_sensitive(self) -> bool {
        match self {
            Bin::Div | Bin::Rem | Bin::Shr => true,
            _ => false,
        }
    }
}

/// Executable mirror of `pcb::corelang::val::CmpRel` (machine-word comparisons).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::val::CmpRel)]
pub enum CmpRel {
    /// Bitwise equality (`eq`).
    Eq,
    /// Bitwise inequality (`ne`).
    Ne,
    /// Strict less-than (`lt`).
    Lt,
    /// Non-strict less-or-equal (`le`).
    Le,
}

impl CmpRel {
    /// Canonical lowercase Core text comparison stem (`"eq"`, `"ne"`, `"lt"`, `"le"`).
    pub open(pub) fn mnemonic(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            CmpRel::Eq => "eq",
            CmpRel::Ne => "ne",
            CmpRel::Lt => "lt",
            CmpRel::Le => "le",
        }
    }
}

/// Executable mirror of `pcb::corelang::types::TyIx` (dense index into `FunSpec.types`).
#[derive(Copy, Clone, Eq, Ord, Hash, Default, Quote)]
#[quote_of(pcb::corelang::types::TyIx)]
pub struct TyIx(pub u32);

impl TyIx {
    /// Constructs a `TyIx` from dense index `idx`.
    pub open(pub) fn new(idx: u32) -> (t: TyIx)
        ensures t.0 == idx
    {
        TyIx(idx)
    }

    /// Extracts the underlying dense `u32` index.
    pub open(pub) fn index(self) -> (idx: u32)
        ensures idx == self.0
    {
        self.0
    }
}

/// Executable mirror of `pcb::corelang::types::TyShape` (structural slot shapes in `FunSpec.types`).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::corelang::types::TyShape)]
pub enum TyShape {
    /// Zero-sized unit type `()`.
    Unit,
    /// Boolean scalar `bool`.
    Bool,
    /// Fixed-width signless machine word (`W8`, `W16`, `W32`, `W64`).
    Word(W),
    /// By-value aggregate storing component `TyIx`s in a 16-way `Radix` (`< self`).
    Agg(Radix<TyIx>),
    /// Fixed-length array `[Elem; N]`.
    Arr(TyIx, u64),
    /// Frozen shared slice `&[Elem]`.
    Slice(TyIx),
    /// Raw 64-bit pointer `*const T` / `*mut T`.
    Ptr,
    /// First-class function value.
    Fn,
    /// Linear memory permission token.
    Tok,
    /// Generic type parameter `Param(i)` in polymorphic Core₀.
    Param(u32),
}

impl Drop for TyShape {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TyShape::Agg(fields) => {
                let _ = fields;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `pcb::corelang::tok::TokPrim` (linear token manipulation primitives).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::tok::TokPrim)]
pub enum TokPrim {
    /// Splits `Tok::Cells` at index `k` (or unpacks `Tok::Pair` at `k == 0`).
    Split(u64),
    /// Joins two live tokens into `Tok::Pair`.
    Join,
    /// Carves out single-element token `i` from `Tok::Cells`.
    Take(u64),
    /// Restores single-element token `i` back into `Tok::Cells`.
    PutElem(u64),
    /// Freezes a mutable token region for shared slice reads.
    Freeze,
    /// Thaws a frozen token region back to exclusive access.
    Thaw,
}

/// Executable mirror of `pcb::corelang::tok::ByteCell` (byte-slot state inside `Tok::Bytes`).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::tok::ByteCell)]
pub enum ByteCell {
    /// Split or taken out; not owned by this token.
    Carved,
    /// Owned, currently uninitialized.
    Uninit,
    /// Owned and initialized with byte `b`.
    Init(u8),
}

/// Executable mirror of `pcb::corelang::tok::OptVal` (typed cell state inside `Tok::Cells`).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::corelang::tok::OptVal)]
pub enum OptVal {
    /// Taken out via `TokPrim::Take`.
    Carved,
    /// Owned, currently uninitialized.
    None,
    /// Owned and initialized with runtime value `Val`.
    Some(Box<Val>),
}

impl Drop for OptVal {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            OptVal::Some(v) => {
                let _ = v;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `pcb::corelang::tok::Tok` (linear memory permission token).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::corelang::tok::Tok)]
pub enum Tok {
    /// Typed cell or cell-array permission `(base, elem_ty, cells)`.
    Cells(u64, TyIx, Vec<OptVal>),
    /// Raw byte-region permission `(base, bytes)`.
    Bytes(u64, Vec<ByteCell>),
    /// Disjoint conjunction of two tokens.
    Pair(Box<Tok>, Box<Tok>),
    /// Empty zero-footprint permission token.
    Empty,
}

impl Drop for Tok {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            Tok::Cells(_, _, cells) => {
                let _ = cells;
            }
            Tok::Bytes(_, bytes) => {
                let _ = bytes;
            }
            Tok::Pair(a, b) => {
                let _ = (a, b);
            }
            Tok::Empty => {}
        }
    }
}

/// Executable mirror of `pcb::corelang::val::Val` (Core runtime/literal value domain).
///
/// `Vec<Val>` fields on `Agg` and `Arr` quote directly to unnested 16-way `pcb::corelang::val::ValRadix`
/// literals (`numNested == 0`).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::corelang::val::Val)]
pub enum Val {
    /// Unit value `()`.
    Unit,
    /// Boolean scalar `bool`.
    Bool(bool),
    /// Signless machine word `Word(w, n)` (`n < 2^w`).
    Word(W, u64),
    /// By-value aggregate `(tag, fields)`.
    Agg(u64, Vec<Val>),
    /// Fixed-size array or frozen shared slice value.
    Arr(Vec<Val>),
    /// Raw 64-bit virtual address.
    Ptr(u64),
    /// First-class function reference.
    Fn(FunId),
    /// Linear memory permission token.
    Tok(Box<Tok>),
}

impl Drop for Val {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            Val::Agg(_, fields) => {
                let _ = fields;
            }
            Val::Arr(elems) => {
                let _ = elems;
            }
            Val::Tok(tok) => {
                let _ = tok;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `pcb::corelang::tags::PrimKey` (closed primitive key family).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::tags::PrimKey)]
pub enum PrimKey {
    /// Checked binary arithmetic or shift.
    ArithChk(Bin, Sg, W),
    /// Explicit wrapping binary arithmetic or shift.
    ArithWrap(Bin, Sg, W),
    /// Constant-folded `/`, `%`, `<<`, or `>>`.
    ArithFolded(Bin, Sg, W),
    /// Total bitwise binary operation (`&`, `|`, `^`).
    Bitwise(Bin, W),
    /// Total machine-word comparison.
    Cmp(CmpRel, Sg, W),
    /// Lossless `as` widening conversion.
    Widen(Sg, W, W),
    /// Explicit bit truncation `T::truncate`.
    Trunc(W, W),
    /// Explicit checked narrowing `T::narrow`.
    Narrow(Sg, W, Sg, W),
    /// Bitwise complement `!x`.
    BitNot(W),
    /// Logical negation `!b`.
    BoolNot,
    /// Total branchless `select`.
    Select,
    /// Aggregate construction `CoreOp::Make`.
    AggMake,
    /// Non-linear aggregate field projection `CoreOp::Get`.
    AggGet,
    /// Linear aggregate field extraction `CoreOp::Take`.
    AggTake,
    /// Enum discriminant tag read `CoreOp::Tag`.
    AggTag,
    /// Consuming aggregate field update `CoreOp::SetField`.
    AggSetField,
    /// Small fixed-array splat `CoreOp::ArrSplat`.
    ArrSplat,
    /// Checked array/slice indexing `CoreOp::Index`.
    IdxChk,
    /// Checked consuming array update `CoreOp::Update`.
    UpdChk,
    /// Explicit unchecked indexing `CoreOp::IndexU`.
    IdxUnchecked,
    /// Explicit unchecked consuming update `CoreOp::UpdateU`.
    UpdUnchecked,
    /// Array/slice length `CoreOp::Len`.
    SliceLen,
    /// Checked sub-slice `CoreOp::SubSlice`.
    SubSlice,
    /// Token-authorized pointer load `CoreOp::Load`.
    PtrLoad,
    /// Token-authorized pointer store `CoreOp::Store`.
    PtrStore,
    /// Wrapping pointer offset `CoreOp::PtrAdd`.
    PtrAdd,
    /// Linear token manipulation `CoreOp::TokOp`.
    TokManip(TokPrim),
    /// Frozen shared slice projection `CoreOp::SliceOf`.
    TokSliceOf,
    /// First-class function constant `CoreOp::FnRef`.
    FnVal,
    /// Userland `#[ext_op(def)]` extension operation `CoreOp::Ext`.
    ExtOp(OpKey),
}

impl PrimKey {
    /// Whether `self` carries signed `Sg::S` arithmetic semantics.
    pub open(pub) fn is_signed(self) -> bool {
        match self {
            PrimKey::ArithChk(_, Sg::S, _)
            | PrimKey::ArithWrap(_, Sg::S, _)
            | PrimKey::ArithFolded(_, Sg::S, _)
            | PrimKey::Cmp(_, Sg::S, _)
            | PrimKey::Widen(Sg::S, _, _) => true,
            _ => false,
        }
    }
}

/// Executable mirror of `pcb::corelang::tags::SurfTag` (surface syntax tag on Core ops).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::tags::SurfTag)]
pub enum SurfTag {
    /// Surface binary arithmetic/shift operator (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`).
    OpArith(Bin, Sg),
    /// Constant-folded `/`, `%`, `<<`, or `>>`.
    FoldedArith(Bin, Sg),
    /// Explicit `wrapping_*` method.
    MethodWrap(Bin, Sg),
    /// Surface bitwise operator (`&`, `|`, `^`).
    OpBitwise(Bin),
    /// Surface comparison operator (`==`, `!=`, `<`, `<=`).
    OpCmp(CmpRel, Sg),
    /// Lossless `as` widening cast.
    CastAs(Sg, W),
    /// Explicit `T::truncate(x)` method.
    MethodTrunc(W),
    /// Explicit checked `T::narrow(x)` method.
    MethodNarrow(Sg, Sg, W),
    /// Surface `!x` on machine words.
    OpBitNot,
    /// Surface `!b` on `bool`.
    OpBoolNot,
    /// Branchless `lang::prim::select`.
    CondSelect,
    /// Struct / enum / tuple / closure aggregate construction.
    AggMake,
    /// Non-linear field projection `s.f`.
    AggGet,
    /// Linear field extraction (`Take`).
    AggTake,
    /// Enum variant tag inspection.
    AggTag,
    /// Consuming field assignment `s.f = v`.
    AggSetField,
    /// Small `[v; N]` literal (`N <= 16`).
    ArrSplat,
    /// Checked subscript read `a[i]`.
    SubscriptIdx,
    /// Checked subscript write `a[i] = v`.
    SubscriptUpd,
    /// Explicit `get_unchecked`.
    MethodGetUnchecked,
    /// Explicit `set_unchecked`.
    MethodSetUnchecked,
    /// Array or slice `.len()`.
    MethodLen,
    /// Checked range sub-slice `a[lo..hi]`.
    RangeSubSlice,
    /// Token-authorized raw pointer read.
    PtrLoad,
    /// Token-authorized raw pointer write.
    PtrStore,
    /// Raw pointer `.add(..)` offset.
    PtrOffset,
    /// Linear token split/join/take/put/freeze/thaw operation.
    TokManip(TokPrim),
    /// Frozen slice projection from a token region.
    TokSliceOf,
    /// Function item reference.
    FnVal,
    /// Call to a userland `#[ext_op(def)]` item.
    ExtCall(OpKey),
}

/// Executable mirror of `pcb::corelang::ops::CoreOp` (all 28 straight-line Core operations).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::ops::CoreOp)]
pub enum CoreOp {
    /// Total wrapping word arithmetic/shift or bitwise operation carrying its `PrimKey`.
    Wrap(Bin, W, PrimKey),
    /// Checked binary word arithmetic or shift (traps with `Overflow` or `DivZero`).
    Chk(Bin, Sg, W),
    /// Total word comparison yielding `bool`.
    Cmp(CmpRel, Sg, W),
    /// Lossless zero or sign extension from `w_from` to `w_to`.
    Widen(Sg, W, W),
    /// Explicit low-bit truncation carrying its `PrimKey`.
    Trunc(W, W, PrimKey),
    /// Checked narrowing (traps with `Narrow` if out of range).
    Narrow(Sg, W, Sg, W),
    /// Bitwise complement `!x` on width `W`.
    Not(W),
    /// Boolean negation `!b`.
    BNot,
    /// Total branchless conditional selection `select(cond, v_true, v_false)`.
    Select,
    /// Aggregate construction `(agg_ty, variant_tag)`.
    Make(TyIx, u64),
    /// Non-linear aggregate field projection `agg.idx`.
    Get(u32),
    /// Linear aggregate field extraction returning `(field_val, residual_agg)`.
    Take(u32),
    /// Variant discriminant tag read.
    Tag,
    /// Consuming aggregate field replacement.
    SetField(u32),
    /// Small fixed-array splat `[v; n]` (`n <= 16`).
    ArrSplat(u32),
    /// Checked array/slice indexing `a[i]` (traps with `Bounds`).
    Index,
    /// Checked consuming array update `a[i] = v` (traps with `Bounds`).
    Update,
    /// Explicit unchecked indexing `get_unchecked` carrying its `PrimKey`.
    IndexU(PrimKey),
    /// Explicit unchecked consuming array update `set_unchecked` carrying its `PrimKey`.
    UpdateU(PrimKey),
    /// Array or slice length query.
    Len,
    /// Checked sub-slice `a[lo..hi]` (traps with `Bounds`).
    SubSlice,
    /// Token-authorized raw memory load at `TyIx`.
    Load(TyIx),
    /// Token-authorized raw memory store at `TyIx`.
    Store(TyIx),
    /// Wrapping 64-bit pointer offset at `TyIx`.
    PtrAdd(TyIx),
    /// Linear permission token manipulation.
    TokOp(TokPrim),
    /// Reads initialized cells of `Tok::Cells` as a frozen slice.
    SliceOf(TyIx),
    /// Materializes a first-class function value `Val::Fn(fid)`.
    FnRef(FunId),
    /// Invokes a userland `#[ext_op(def)]` extension operation.
    Ext(OpKey),
}

impl CoreOp {
    /// Whether `self` may synchronously trap and therefore requires an `@site` annotation in Core text.
    pub open(pub) fn may_trap(self) -> bool {
        match self {
            CoreOp::Chk(_, _, _)
            | CoreOp::Narrow(_, _, _, _)
            | CoreOp::Index
            | CoreOp::Update
            | CoreOp::SubSlice => true,
            _ => false,
        }
    }

    /// Whether `self` consumes its first operand slot even when non-linear.
    pub open(pub) fn consumes_target_slot(self) -> bool {
        match self {
            CoreOp::SetField(_) | CoreOp::Update | CoreOp::UpdateU(_) => true,
            _ => false,
        }
    }
}

/// Executable mirror of `pcb::corelang::ops::Tagged` (Core op paired with its surface tag).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::corelang::ops::Tagged)]
pub struct Tagged {
    /// Underlying Core operation.
    pub op: CoreOp,
    /// Parser-recorded surface syntax tag checked by `pcb::blk::wf`.
    pub tag: SurfTag,
}

impl Tagged {
    /// Constructs a `Tagged` Core operation from `(op, tag)`.
    pub open(pub) fn new(op: CoreOp, tag: SurfTag) -> (t: Tagged)
        ensures t.op == op && t.tag == tag
    {
        Tagged { op, tag }
    }
}

// ---- Mixed-Mode `ir::Dialect` Trait -----------------------------------------------------------------

/// Mixed-mode executable dialect interface extending ghost `pcb::dialect::Dialect`.
///
/// Every compiler and machine dialect implements `pcb::dialect::Dialect` (ghost semantics) and
/// `ir::dialect::Dialect` (exec data mirrors quoting to the ghost types via `door::api::Quote`).
/// Mirrors carry data only and never define a second semantics.
pub trait Dialect: GhostDialect {
    /// Executable value literal mirror quoting to `Self::Val`.
    type ValX: Clone + Eq + Quote<G = Self::Val>;
    /// Executable straight-line operation mirror quoting to `Self::Op`.
    type OpX: Copy + Eq + Quote<G = Self::Op>;
    /// Executable slot-type mirror quoting to `Self::Ty`.
    type TyX: Copy + Eq + Quote<G = Self::Ty>;
    /// Executable per-function specification mirror quoting to `Self::Spec`.
    type SpecX: Clone + Eq + Quote<G = Self::Spec>;

    /// Canonical dialect header name printed after `dialect ` (for example `"core"`, `"mir"`, `"a64.sel"`).
    fn dialect_name() -> (name: &'static str)
        ensures !name.is_empty();
}

// ---- Core Executable Dialect `CoreDX` & `CoreD<Wo, X>` Bridge ---------------------------------------

/// Default empty-answer world `Oracle` backing the concrete `CoreDX` dialect tag.
pub ghost struct DefaultOracle;

impl Oracle for DefaultOracle {
    open(pub) fn answer(_trace: CoreTrace, _ext: GhostExternId, _args: Seq<GhostVal>) -> Seq<GhostVal> {
        Seq::empty()
    }
}

/// Concrete Core executable dialect tag.
///
/// Pairs the Core ghost semantics (`pcb::corelang::dialect::core_step_op::<EmptyExts>`,
/// `DefaultOracle`) with `ir`'s Core executable mirrors (`Val`, `Tagged`, `TyIx`, `FunSpec`) so
/// tools such as `ir/text.tl` operate on `FunArena<CoreDX>` and `ProgArena<CoreDX>` without
/// carrying generic `Oracle` / `Exts` parameters.
#[derive(Copy, Clone, Eq, Default)]
pub struct CoreDX;

impl GhostDialect for CoreDX {
    type Val = GhostVal;
    type St = CoreTrace;
    type Op = GhostTagged;
    type Ty = GhostTyIx;
    type Spec = GhostFunSpec;

    open(pub) fn op(o: GhostTagged, args: Seq<GhostVal>, s: CoreTrace) -> Step<GhostVal, CoreTrace> {
        core_step_op::<EmptyExts>(o, args, s)
    }

    open(pub) fn test(v: GhostVal) -> Option<bool> {
        core_test(v)
    }

    open(pub) fn key(v: GhostVal) -> Option<Nat> {
        core_key(v)
    }

    open(pub) fn fn_target(v: GhostVal) -> Option<GhostFunId> {
        core_fn_target(v)
    }

    open(pub) fn ext_call(
        ext: GhostExternId,
        args: Seq<GhostVal>,
        s: CoreTrace,
    ) -> Step<GhostVal, CoreTrace> {
        core_ext_call::<DefaultOracle>(ext, args, s)
    }
}

impl DialectReq for CoreDX {
    open(pub) fn req(spec: GhostFunSpec, args: Seq<GhostVal>, s: CoreTrace) -> Prop {
        eval_pre_clauses(spec.contract.pre, args, s)
    }
}

impl DialectBoundary for CoreDX {
    open(pub) fn entry_repr(
        i: &GhostMachIface,
        _f: GhostFunId,
        args: Seq<GhostVal>,
        tr: CoreTrace,
        abs_args: Seq<GhostVal>,
        abs_tr: CoreTrace,
    ) -> Prop {
        args == abs_args
            && tr == abs_tr
            && args.len() == i.arity
            && eval_pre_clauses(i.pre_clauses, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &GhostMachIface,
        _f: GhostFunId,
        _init_args: Seq<GhostVal>,
        _init_st: CoreTrace,
        ret_vals: Seq<GhostVal>,
        ret_tr: CoreTrace,
        abs_ret: Seq<GhostVal>,
        abs_tr: CoreTrace,
    ) -> Prop {
        ret_vals == abs_ret && ret_tr == abs_tr && ret_vals.len() == i.ret_arity
    }

    open(pub) fn may_exhaust() -> bool {
        false
    }

    open(pub) fn spec_matches_iface(fd: &GhostFun<CoreDX>, i: &GhostMachIface) -> Prop {
        fd.arity == i.arity && fd.spec.contract.pre == i.pre_clauses
    }

    law entry_implies_req(fd, i, f, args, s, abs_args, tr)
        by crush([CoreDX::spec_matches_iface, CoreDX::entry_repr, CoreDX::req]);
}

impl Composes for CoreDX {
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &GhostMachIface) {
        by crush([
            composes_of_realizable_det::<A, CoreDX, B>(i),
            CoreDX::may_exhaust,
            CoreDX::entry_repr,
            CoreDX::ret_repr,
        ])
    }
}

impl Dialect for CoreDX {
    type ValX = Val;
    type OpX = Tagged;
    type TyX = TyIx;
    type SpecX = FunSpec;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "core"
    {
        "core"
    }
}

/// Connects parameterized ghost `pcb::corelang::dialect::CoreD<Wo, X>` to the same Core exec mirrors
/// so generic Core passes (`Pass<CoreD<Wo, X>, ..>`) share `FunArena` and `ProgArena` directly.
impl<Wo: Oracle, X: Exts> Dialect for CoreD<Wo, X> {
    type ValX = Val;
    type OpX = Tagged;
    type TyX = TyIx;
    type SpecX = FunSpec;

    open(pub) fn dialect_name() -> (name: &'static str)
        ensures name == "core"
    {
        "core"
    }
}

// ---- Container & Point Laws -------------------------------------------------------------------------

/// `Tree::new()` is empty and trivially strictly sorted.
#[simp]
pub law tree_new_is_empty_and_sorted<K: Ord, V>()
    ensures Tree::<K, V>::new().len() == 0usize && tree_entries_sorted(Tree::<K, V>::new().view())
    by crush([Tree::<K, V>::new::ensures(), tree_entries_sorted, Seq::empty]);

/// `Radix::new()` has zero slots.
#[simp]
pub law radix_new_is_empty<V>()
    ensures Radix::<V>::new().len() == 0usize && Radix::<V>::new().view() == Seq::empty()
    by crush([Radix::<V>::new::ensures(), Seq::empty]);

/// `BitSet::empty()` represents zero (`view() == 0`).
#[simp]
pub law bitset_empty_is_zero()
    ensures BitSet::empty().view() == 0
    by crush([BitSet::empty::ensures()]);

/// Packing and unpacking any `Pt` is an exact round-trip identity.
#[simp]
pub law pt_pack_unpack_roundtrip(pt: Pt)
    ensures Pt::unpack(pt.pack()) == pt
    by bv;
