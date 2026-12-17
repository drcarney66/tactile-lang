//! Open-addressed linear-probing `HashMap<K, V>` over `PointsToArray` tokens (`std/alloc/hashmap.tl`).
//!
//! Models an open-addressed power-of-two table backed by `PointsToArray<Bucket<K, V>>`, viewing
//! as `std::spec::map::Map<K, V>`.
//! Pure value-oriented `Hash` (`std/hash.tl`) allows probe-chain invariants to be stated directly
//! in the struct invariant without effectful hashers.
//!
//! Supports `new`, `with_capacity`, `try_with_capacity`, `len`, `is_empty`, `capacity`, `get`,
//! `contains_key`, `insert`, `remove`, `rehash`, `reserve`, `clear`, closure-scoped `update` and
//! `update_or_insert` (replacing Rust's `Entry` API under second-class `&mut`),
//! `Index<&K>`, `Drop` (`Alloc + K::Drop + V::Drop`), and map lookup laws.
//!
//! All trait implementations are written by hand (no `#[derive]` inside `std`).

use crate::alloc::alloc::{
    Alloc, TryAllocArray, alloc_array, alloc_overflow, array_size_fits, check_array_size,
    checked_cap_add, dealloc_array, try_alloc_array,
};
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::hash::{Hash, hash_one};
use crate::mem::{drop, replace, size_of};
use crate::ptr::drop_prefix;
use crate::spec::map::Map;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::drop::Drop;
use lang::fnops::{FnMut, FnOnce};
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{isize, usize};
use lang::ops::Index;
use lang::option::Option;
use lang::ptr::dangling_mut;
use lang::seq::Seq;
use lang::tok::PointsToArray;
use lang::trap::unreachable;
use tactics_api::attrs::simp;

// ---- Open-addressed bucket representation & ghost table invariants ----------------------------------

/// One slot in the open-addressed hash table.
enum Bucket<K, V> {
    /// Never occupied since the last allocation/rehash; terminates probe chains.
    Empty,
    /// Previously occupied and later removed; skipped during search, reusable on insert.
    Tombstone,
    /// Live `(key, value)` entry.
    Occupied(K, V),
}

/// Partial bucket-array guard used by `HashMap::clone` so any `ctl` abort during `K::clone()` or
/// `V::clone()` drops the initialized prefix `0..init` and frees backing memory cleanly.
struct BucketBuf<K, V> {
    ptr: *mut Bucket<K, V>,
    cap: usize,
    init: usize,
    ghost cells: PointsToArray<Bucket<K, V>>,
} invariant {
    self.cells.base() == self.ptr.addr()
        && self.cells.count() == self.cap
        && self.init <= self.cap
        && (self.cap as Int) * (size_of::<Bucket<K, V>>() as Int) <= (isize::MAX as Int)
        && !self.cells.is_frozen()
        && self.cells.init_prefix(self.init)
}

impl<K, V> Drop for BucketBuf<K, V> {
    effect E = Alloc + K::Drop + V::Drop;

    fn drop(self) with Alloc + K::Drop + V::Drop {
        let BucketBuf { ptr, cap, init, ghost mut cells } = self;
        drop_prefix(ptr, ghost &mut cells, init);
        dealloc_array(ptr, ghost cells, cap);
    }
}

/// Minimum non-zero power-of-two bucket table capacity (`4` slots).
pub const MIN_HASHMAP_CAP: usize = 4usize;

/// Linear-probing slot index for key `k` at probe step `step` in a table of size `cap > 0`.
pub open(pub) ghost fn probe_index<K: Hash>(k: K, cap: Nat, step: Nat) -> Nat
    requires cap > 0
{
    ((hash_one(&k) as Nat) + step) % cap
}

/// Table size that keeps `required` entries under the load factor,
/// `(required + 2).next_power_of_two() * 2`; stops the program through `alloc_overflow()` when
/// that does not fit `usize` (`required > 2^61`).
fn grown_table_cap(required: usize) -> (cap: usize) with Alloc
    ensures required <= 0x2000_0000_0000_0000usize
    ensures cap >= MIN_HASHMAP_CAP && cap.is_power_of_two() && (required as Int) < (cap as Int)
{
    if required > 0x2000_0000_0000_0000usize {
        alloc_overflow();
    }
    (required + 2usize).next_power_of_two() * 2usize
}

/// Whether no two distinct slots in `slots` contain equal occupied keys.
ghost fn buckets_unique_keys<K: Eq, V>(slots: Seq<Bucket<K, V>>) -> Prop {
    forall i: Nat, j: Nat {
        i < slots.len() && j < slots.len() && i != j ==> match (slots.index_at(i), slots.index_at(j)) {
            (Bucket::Occupied(k1, _), Bucket::Occupied(k2, _)) => k1 != k2,
            _ => true,
        }
    }
}

/// Probe-chain integrity: for every occupied slot `i` holding `(k, _)`, there is a probe distance
/// `d < slots.len()` reaching `i` from `hash_one(&k)` with no `Bucket::Empty` slot strictly before `d`.
ghost fn probe_chain_intact<K: Eq + Hash, V>(slots: Seq<Bucket<K, V>>) -> Prop {
    slots.len() == 0 || forall i: Nat {
        i < slots.len() ==> match slots.index_at(i) {
            Bucket::Occupied(k, _) => exists d: Nat {
                d < slots.len()
                    && probe_index(k, slots.len(), d) == i
                    && forall s: Nat {
                        s < d ==> match slots.index_at(probe_index(k, slots.len(), s)) {
                            Bucket::Empty => false,
                            _ => true,
                        }
                    }
            },
            _ => true,
        }
    }
}

/// Equivalence between the physical `slots` sequence and the abstract mathematical `Map<K, V>`.
ghost fn buckets_agree_with_map<K: Eq + Hash, V>(
    slots: Seq<Bucket<K, V>>,
    m: Map<K, V>,
) -> Prop {
    (forall i: Nat {
        i < slots.len() ==> match slots.index_at(i) {
            Bucket::Occupied(k, v) => m.get(k) == Option::Some(v),
            _ => true,
        }
    }) && (forall k: K, v: V {
        m.get(k) == Option::Some(v) ==> exists i: Nat {
            i < slots.len() && slots.index_at(i) == Bucket::Occupied(k, v)
        }
    })
}

/// Combined well-formedness predicate linking open-addressed bucket slots to `Map<K, V>`.
ghost fn buckets_wf<K: Eq + Hash, V>(
    slots: Seq<Bucket<K, V>>,
    m: Map<K, V>,
) -> Prop {
    buckets_unique_keys(slots) && probe_chain_intact(slots) && buckets_agree_with_map(slots, m)
}

/// Ghost count of occupied slots in `slots`.
ghost fn count_occupied<K, V>(slots: Seq<Bucket<K, V>>) -> Nat
    decreases slots.len()
{
    if slots.len() == 0 {
        0
    } else {
        let rest = count_occupied(slots.subrange(0, slots.len() - 1));
        match slots.index_at(slots.len() - 1) {
            Bucket::Occupied(_, _) => rest + 1,
            _ => rest,
        }
    }
}

/// Ghost count of tombstone slots in `slots`.
ghost fn count_tombstones<K, V>(slots: Seq<Bucket<K, V>>) -> Nat
    decreases slots.len()
{
    if slots.len() == 0 {
        0
    } else {
        let rest = count_tombstones(slots.subrange(0, slots.len() - 1));
        match slots.index_at(slots.len() - 1) {
            Bucket::Tombstone => rest + 1,
            _ => rest,
        }
    }
}

// ---- `HashMap<K, V>` definition and `View` ----------------------------------------------------------

/// Open-addressed hash map over a linear `PointsToArray` token, viewing as `Map<K, V>`.
pub struct HashMap<K: Eq + Hash, V> {
    buckets: *mut Bucket<K, V>,
    cap: usize,
    len: usize,
    tombstones: usize,
    ghost cells: PointsToArray<Bucket<K, V>>,
    ghost model: Map<K, V>,
} invariant {
    self.cells.base() == self.buckets.addr()
        && self.cells.count() == self.cap
        && !self.cells.is_frozen()
        && (self.cap == 0usize || (self.cap >= MIN_HASHMAP_CAP && self.cap.is_power_of_two()))
        && (self.cap as Int) * (size_of::<Bucket<K, V>>() as Int) <= (isize::MAX as Int)
        && self.cells.init_prefix(self.cap)
        && (self.len as Nat) == self.model.len()
        && (self.len as Nat) == count_occupied(self.cells.prefix(self.cap))
        && (self.tombstones as Nat) == count_tombstones(self.cells.prefix(self.cap))
        && (self.cap == 0usize ==> self.len == 0usize && self.tombstones == 0usize)
        && (self.cap > 0usize ==> (self.len as Int) + (self.tombstones as Int) < (self.cap as Int))
        && buckets_wf::<K, V>(self.cells.prefix(self.cap), self.model)
}

impl<K: Eq + Hash, V> View for HashMap<K, V> {
    ghost type V = Map<K, V>;

    ghost fn view(&self) -> Map<K, V> {
        self.model
    }
}

// ---- Inherent methods on `HashMap<K, V>` ------------------------------------------------------------

impl<K: Eq + Hash, V> HashMap<K, V> {
    /// Creates an empty `HashMap<K, V>` without allocating (empty effect row).
    pub fn new() -> (m: HashMap<K, V>)
        ensures m.len() == 0usize && m.capacity() == 0usize && m.view() == Map::empty()
    {
        let p = dangling_mut::<Bucket<K, V>>();
        HashMap {
            buckets: p,
            cap: 0usize,
            len: 0usize,
            tombstones: 0usize,
            ghost cells: PointsToArray::empty(p.addr()),
            ghost model: Map::empty(),
        }
    }

    /// Creates an empty `HashMap<K, V>` with a power-of-two table of at least `min_cap` slots.
    ///
    /// Stops the program through the allocator's out-of-memory exit when that table does not fit
    /// one allocation or the allocator refuses.
    pub fn with_capacity(min_cap: usize) -> (m: HashMap<K, V>) with Alloc
        ensures m.len() == 0usize && m.view() == Map::empty()
        ensures min_cap == 0usize ==> m.capacity() == 0usize
        ensures min_cap > 0usize ==> m.capacity() >= min_cap
    {
        if min_cap == 0usize {
            return HashMap::new();
        }
        if min_cap > 0x4000_0000_0000_0000usize {
            alloc_overflow();
        }
        let cap = if min_cap < MIN_HASHMAP_CAP { MIN_HASHMAP_CAP } else { min_cap.next_power_of_two() };
        check_array_size(cap, size_of::<Bucket<K, V>>());
        let (buckets, ghost mut cells) = alloc_array::<Bucket<K, V>>(cap);
        for i in 0usize..cap
            invariant cells.base() == buckets.addr() && cells.count() == cap && !cells.is_frozen()
            invariant cells.init_prefix(i)
            invariant forall j in 0usize..i { cells.value(j) == Bucket::Empty }
        {
            buckets.write_at(ghost &mut cells, i, Bucket::Empty);
        }
        HashMap {
            buckets,
            cap,
            len: 0usize,
            tombstones: 0usize,
            ghost cells,
            ghost model: Map::empty(),
        }
    }

    /// Fallible `with_capacity`, returning `Option::None` if the allocator refuses.
    /// Also returns `Option::None` when that table does not fit one allocation.
    pub fn try_with_capacity(min_cap: usize) -> (r: Option<HashMap<K, V>>) with Alloc
        ensures match r {
            Option::Some(m) => m.len() == 0usize && m.view() == Map::empty()
                && (min_cap > 0usize ==> m.capacity() >= min_cap),
            Option::None => min_cap > 0usize,
        }
    {
        if min_cap == 0usize {
            return Option::Some(HashMap::new());
        }
        if min_cap > 0x4000_0000_0000_0000usize {
            return Option::None;
        }
        let cap = if min_cap < MIN_HASHMAP_CAP { MIN_HASHMAP_CAP } else { min_cap.next_power_of_two() };
        if !array_size_fits(cap, size_of::<Bucket<K, V>>()) {
            return Option::None;
        }
        match try_alloc_array::<Bucket<K, V>>(cap) {
            TryAllocArray::Ok { ptr: buckets, ghost mut cells } => {
                for i in 0usize..cap
                    invariant cells.base() == buckets.addr() && cells.count() == cap && !cells.is_frozen()
                    invariant cells.init_prefix(i)
                    invariant forall j in 0usize..i { cells.value(j) == Bucket::Empty }
                {
                    buckets.write_at(ghost &mut cells, i, Bucket::Empty);
                }
                Option::Some(HashMap {
                    buckets,
                    cap,
                    len: 0usize,
                    tombstones: 0usize,
                    ghost cells,
                    ghost model: Map::empty(),
                })
            }
            TryAllocArray::Oom => Option::None,
        }
    }

    /// Number of live `(key, value)` entries stored in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.len
    }

    /// Whether `self` contains zero live entries.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> self.view().is_empty()
    {
        self.len() == 0usize
    }

    /// Allocated power-of-two bucket count (`0` when unallocated).
    pub fn capacity(&self) -> (c: usize)
        ensures c == 0usize || (c >= MIN_HASHMAP_CAP && c.is_power_of_two())
    {
        self.cap
    }

    /// Returns `true` iff `self` currently maps key `*k`.
    pub fn contains_key(&self, k: &K) -> (found: bool)
        ensures found == self.view().contains_key(*k)
    {
        self.get(k).is_some()
    }

    /// Looks up `*k` in `self`, returning a shared borrow `&V` (receiver default loan: `self` alone,
    /// so `k` is not borrowed).
    pub fn get(&self, k: &K) -> (r: Option<&V>)
        ensures match r {
            Option::Some(v) => self.view().get(*k) == Option::Some(*v),
            Option::None => self.view().get(*k) == Option::None,
        }
    {
        if self.cap == 0usize {
            return Option::None;
        }
        let mask = self.cap - 1usize;
        let start = (hash_one(k) as usize) & mask;
        for step in 0usize..self.cap
            invariant forall s in 0usize..step {
                match self.cells.value(start.wrapping_add(s) & mask) {
                    Bucket::Occupied(ek, _) => ek != *k,
                    Bucket::Tombstone => true,
                    Bucket::Empty => false,
                }
            }
        {
            let idx = start.wrapping_add(step) & mask;
            match self.buckets.as_ref_at(ghost &self.cells, idx) {
                Bucket::Empty => return Option::None,
                Bucket::Tombstone => {}
                Bucket::Occupied(ek, ev) => {
                    if ek.eq(k) {
                        return Option::Some(ev);
                    }
                }
            }
        }
        Option::None
    }

    /// Linearly probes for `*k` in a non-empty table, returning `(true, idx)` when found or
    /// `(false, target)` at the first reusable tombstone (else terminating `Bucket::Empty`).
    fn find_slot(&self, k: &K) -> (found: bool, idx: usize)
        requires self.invariant() && self.cap > 0usize
        ensures idx < self.cap
        ensures found ==> match self.cells.value(idx) {
            Bucket::Occupied(ek, _) => ek == *k,
            _ => false,
        }
        ensures !found ==> (match self.cells.value(idx) {
            Bucket::Occupied(_, _) => false,
            _ => true,
        }) && !self.model.contains_key(*k)
        ensures !found ==> exists d: Nat {
            d < (self.cap as Nat)
                && probe_index(*k, self.cap as Nat, d) == (idx as Nat)
                && forall s: Nat {
                    s < d ==> match self.cells.prefix(self.cap).index_at(probe_index(*k, self.cap as Nat, s)) {
                        Bucket::Empty => false,
                        _ => true,
                    }
                }
        }
    {
        let mask = self.cap - 1usize;
        let start = (hash_one(k) as usize) & mask;
        let mut first_tomb: Option<usize> = Option::None;
        let mut step: usize = 0usize;
        while step < self.cap
            invariant step <= self.cap
            invariant match first_tomb {
                Option::Some(ti) => ti < self.cap && self.cells.value(ti) == Bucket::Tombstone,
                Option::None => true,
            }
            invariant forall s in 0usize..step {
                match self.cells.value(start.wrapping_add(s) & mask) {
                    Bucket::Occupied(ek, _) => ek != *k,
                    Bucket::Tombstone => true,
                    Bucket::Empty => false,
                }
            }
            decreases self.cap - step
        {
            let idx = start.wrapping_add(step) & mask;
            match self.buckets.as_ref_at(ghost &self.cells, idx) {
                Bucket::Empty => {
                    let target = match first_tomb {
                        Option::Some(ti) => ti,
                        Option::None => idx,
                    };
                    return (false, target);
                }
                Bucket::Tombstone => {
                    if first_tomb.is_none() {
                        first_tomb = Option::Some(idx);
                    }
                }
                Bucket::Occupied(ek, _) => {
                    if ek.eq(k) {
                        return (true, idx);
                    }
                }
            }
            step += 1usize;
        }
        unreachable()
    }

    /// Inserts `(k, v)` into `self`, returning the displaced previous value if `k` was already present.
    ///
    /// Automatically rehashes when load factor `(len + tombstones + 1) * 4 > cap * 3`; a rehash
    /// stops the program through the allocator's out-of-memory exit when the larger table does not
    /// fit one allocation or is refused.
    pub fn insert(&mut self, k: K, v: V) -> (prev: Option<V>) with Alloc + K::Drop
        ensures prev == old(self).view().get(k)
        ensures self.view() == old(self).view().insert(k, v)
    {
        if self.cap == 0usize || (self.len + self.tombstones + 1usize) > (self.cap - (self.cap / 4usize)) {
            let new_cap = grown_table_cap(self.len);
            self.rehash(new_cap);
        }
        let (_found, idx) = self.find_slot(&k);
        let ghost k0 = k;
        let ghost v0 = v;
        match self.buckets.replace_at(ghost &mut self.cells, idx, Bucket::Occupied(k, v)) {
            Bucket::Occupied(old_k, old_v) => {
                drop(old_k);
                ghost self.model = self.model.insert(k0, v0);
                Option::Some(old_v)
            }
            Bucket::Tombstone => {
                self.len += 1usize;
                self.tombstones -= 1usize;
                ghost self.model = self.model.insert(k0, v0);
                Option::None
            }
            Bucket::Empty => {
                self.len += 1usize;
                ghost self.model = self.model.insert(k0, v0);
                Option::None
            }
        }
    }

    /// Removes `*k` from `self`, marking its slot as a `Tombstone` and returning its previous value.
    pub fn remove(&mut self, k: &K) -> (prev: Option<V>) with K::Drop
        ensures prev == old(self).view().get(*k)
        ensures self.view() == old(self).view().remove(*k)
    {
        if self.len == 0usize || self.cap == 0usize {
            return Option::None;
        }
        let (found, idx) = self.find_slot(k);
        if !found {
            return Option::None;
        }
        match self.buckets.replace_at(ghost &mut self.cells, idx, Bucket::Tombstone) {
            Bucket::Occupied(old_k, old_v) => {
                drop(old_k);
                self.len -= 1usize;
                self.tombstones += 1usize;
                ghost self.model = self.model.remove(*k);
                Option::Some(old_v)
            }
            Bucket::Empty | Bucket::Tombstone => unreachable(),
        }
    }

    /// Runs non-escaping `f` in place on the value mapped to `*k` if present, returning
    /// `Option::Some(r)` or `Option::None` if `*k` is absent (restores table invariant even on `ctl`
    /// abort exits).
    pub fn update<R, effect E, F: FnOnce(&mut V) -> R with E>(
        &mut self,
        k: &K,
        f: F,
    ) -> (r: Option<R>) with E + F::Drop
        requires match self.view().get(*k) {
            Option::Some(v) => f.requires(v),
            Option::None => true,
        }
        ensures match (old(self).view().get(*k), r) {
            (Option::Some(v0), Option::Some(out)) => exists v1: V {
                f.ensures(v0, v1, out) && self.view() == old(self).view().insert(*k, v1)
            },
            (Option::None, Option::None) => self.view() == old(self).view(),
            _ => false,
        }
        exits match old(self).view().get(*k) {
            Option::Some(v0) => exists v1: V {
                f.exits(v0, v1) && self.view() == old(self).view().insert(*k, v1)
            },
            Option::None => self.view() == old(self).view(),
        }
    {
        if self.len == 0usize || self.cap == 0usize {
            drop(f);
            return Option::None;
        }
        let (found, idx) = self.find_slot(k);
        if !found {
            drop(f);
            return Option::None;
        }
        let ghost mut cell = self.cells.take(idx);
        defer {
            ghost {
                let new_slot = cell.value();
                self.cells.put(idx, cell);
                match new_slot {
                    Bucket::Occupied(ek, ev) => {
                        self.model = self.model.insert(ek, ev);
                    }
                    Bucket::Empty | Bucket::Tombstone => {}
                }
            }
        }
        let out = self.buckets.add(idx).with_mut(
            ghost &mut cell,
            |slot: &mut Bucket<K, V>| -> (res: R) with E
                requires match *slot {
                    Bucket::Occupied(_, v) => f.requires(v),
                    Bucket::Empty | Bucket::Tombstone => false,
                }
                ensures match (*old(slot), *slot) {
                    (Bucket::Occupied(k0, v0), Bucket::Occupied(k1, v1)) => {
                        k1 == k0 && f.ensures(v0, v1, res)
                    }
                    _ => false,
                }
                exits match (*old(slot), *slot) {
                    (Bucket::Occupied(k0, v0), Bucket::Occupied(k1, v1)) => {
                        k1 == k0 && f.exits(v0, v1)
                    }
                    _ => false,
                }
            {
                match slot {
                    Bucket::Occupied(_, val) => f(val),
                    Bucket::Empty | Bucket::Tombstone => unreachable(),
                }
            },
        );
        Option::Some(out)
    }

    /// Updates the entry for `k` in place, inserting `default` first if `k` is absent
    /// (closure-scoped replacement for Rust's `Entry` API under second-class `&mut`).
    pub fn update_or_insert<R, effect E, F: FnOnce(&mut V) -> R with E>(
        &mut self,
        k: K,
        default: V,
        f: F,
    ) -> (r: R) with Alloc + E + K::Drop + V::Drop + F::Drop
        requires match self.view().get(k) {
            Option::Some(v) => f.requires(v),
            Option::None => f.requires(default),
        }
        ensures exists v1: V {
            self.view() == old(self).view().insert(k, v1)
                && match old(self).view().get(k) {
                    Option::Some(v0) => f.ensures(v0, v1, r),
                    Option::None => f.ensures(default, v1, r),
                }
        }
        exits match old(self).view().get(k) {
            Option::Some(v0) => self.view() == old(self).view()
                || exists v1: V { self.view() == old(self).view().insert(k, v1) && f.exits(v0, v1) },
            Option::None => exists v1: V {
                self.view() == old(self).view().insert(k, v1) && f.exits(default, v1)
            },
        }
    {
        if self.cap == 0usize || (self.len + self.tombstones + 1usize) > (self.cap - (self.cap / 4usize)) {
            let new_cap = grown_table_cap(self.len);
            self.rehash(new_cap);
        }
        let (found, idx) = self.find_slot(&k);
        if !found {
            let ghost k0 = k;
            let ghost d0 = default;
            match self.buckets.replace_at(ghost &mut self.cells, idx, Bucket::Occupied(k, default)) {
                Bucket::Tombstone => {
                    self.len += 1usize;
                    self.tombstones -= 1usize;
                }
                Bucket::Empty => {
                    self.len += 1usize;
                }
                Bucket::Occupied(ek, ev) => {
                    drop(ek);
                    drop(ev);
                    unreachable()
                }
            }
            ghost self.model = self.model.insert(k0, d0);
        } else {
            drop(k);
            drop(default);
        }
        let ghost mut cell = self.cells.take(idx);
        defer {
            ghost {
                let new_slot = cell.value();
                self.cells.put(idx, cell);
                match new_slot {
                    Bucket::Occupied(ek, ev) => {
                        self.model = self.model.insert(ek, ev);
                    }
                    Bucket::Empty | Bucket::Tombstone => {}
                }
            }
        }
        self.buckets.add(idx).with_mut(
            ghost &mut cell,
            |slot: &mut Bucket<K, V>| -> (res: R) with E
                requires match *slot {
                    Bucket::Occupied(_, v) => f.requires(v),
                    Bucket::Empty | Bucket::Tombstone => false,
                }
                ensures match (*old(slot), *slot) {
                    (Bucket::Occupied(k0, v0), Bucket::Occupied(k1, v1)) => {
                        k1 == k0 && f.ensures(v0, v1, res)
                    }
                    _ => false,
                }
                exits match (*old(slot), *slot) {
                    (Bucket::Occupied(k0, v0), Bucket::Occupied(k1, v1)) => {
                        k1 == k0 && f.exits(v0, v1)
                    }
                    _ => false,
                }
            {
                match slot {
                    Bucket::Occupied(_, val) => f(val),
                    Bucket::Empty | Bucket::Tombstone => unreachable(),
                }
            },
        )
    }

    /// Rebuilds the table at power-of-two capacity `new_cap`, discarding all tombstones while
    /// preserving the exact `Map<K, V>` view.
    ///
    /// Stops the program through the allocator's out-of-memory exit when `new_cap` slots do not
    /// fit one allocation or the allocator refuses.
    pub fn rehash(&mut self, new_cap: usize) with Alloc
        requires new_cap >= MIN_HASHMAP_CAP && new_cap.is_power_of_two()
        requires (self.len() as Int) < (new_cap as Int)
        ensures self.view() == old(self).view()
        ensures self.len() == old(self).len()
        ensures self.capacity() == new_cap
    {
        check_array_size(new_cap, size_of::<Bucket<K, V>>());
        let (new_buckets, ghost mut new_cells) = alloc_array::<Bucket<K, V>>(new_cap);
        let mut init_i: usize = 0usize;
        while init_i < new_cap
            invariant init_i <= new_cap
            invariant new_cells.base() == new_buckets.addr() && new_cells.count() == new_cap
            invariant !new_cells.is_frozen() && new_cells.init_prefix(init_i)
            invariant forall j in 0usize..init_i { new_cells.value(j) == Bucket::Empty }
            decreases new_cap - init_i
        {
            new_buckets.write_at(ghost &mut new_cells, init_i, Bucket::Empty);
            init_i += 1usize;
        }
        let new_mask = new_cap - 1usize;
        let old_cap = self.cap;
        let mut moved: usize = 0usize;
        let mut old_i: usize = 0usize;
        while old_i < old_cap
            invariant old_i <= old_cap && moved <= self.len && (moved as Int) < (new_cap as Int)
            invariant self.cells.base() == self.buckets.addr() && self.cells.count() == old_cap
            invariant !self.cells.is_frozen()
            invariant forall j in 0usize..old_cap { self.cells.is_init(j) == (j >= old_i) }
            invariant new_cells.base() == new_buckets.addr() && new_cells.count() == new_cap
            invariant !new_cells.is_frozen() && new_cells.init_prefix(new_cap)
            invariant (moved as Nat) == count_occupied(new_cells.prefix(new_cap))
            invariant count_tombstones(new_cells.prefix(new_cap)) == 0
            invariant buckets_unique_keys::<K, V>(new_cells.prefix(new_cap))
            invariant probe_chain_intact::<K, V>(new_cells.prefix(new_cap))
            invariant forall j in 0usize..old_i {
                match old(self).cells.value(j) {
                    Bucket::Occupied(ok, ov) => exists m in 0usize..new_cap {
                        new_cells.value(m) == Bucket::Occupied(ok, ov)
                    },
                    Bucket::Empty | Bucket::Tombstone => true,
                }
            }
            invariant forall m in 0usize..new_cap {
                match new_cells.value(m) {
                    Bucket::Occupied(nk, nv) => self.model.get(nk) == Option::Some(nv),
                    Bucket::Empty | Bucket::Tombstone => true,
                }
            }
            decreases old_cap - old_i
        {
            match self.buckets.take_at(ghost &mut self.cells, old_i) {
                Bucket::Empty | Bucket::Tombstone => {}
                Bucket::Occupied(k, v) => {
                    let start = (hash_one(&k) as usize) & new_mask;
                    let mut step: usize = 0usize;
                    let mut dst_idx: usize = start;
                    let mut found_empty: bool = false;
                    while step < new_cap
                        invariant step <= new_cap && dst_idx < new_cap && !found_empty
                        invariant forall s in 0usize..step {
                            new_cells.value(start.wrapping_add(s) & new_mask) != Bucket::Empty
                        }
                        decreases new_cap - step
                    {
                        let probe = start.wrapping_add(step) & new_mask;
                        match new_buckets.as_ref_at(ghost &new_cells, probe) {
                            Bucket::Empty => {
                                dst_idx = probe;
                                found_empty = true;
                                break;
                            }
                            Bucket::Tombstone | Bucket::Occupied(_, _) => {
                                step += 1usize;
                            }
                        }
                    }
                    if !found_empty {
                        unreachable()
                    }
                    match new_buckets.replace_at(ghost &mut new_cells, dst_idx, Bucket::Occupied(k, v)) {
                        Bucket::Empty => {
                            moved += 1usize;
                        }
                        Bucket::Tombstone | Bucket::Occupied(_, _) => unreachable(),
                    }
                }
            }
            old_i += 1usize;
        }
        let old_buckets = self.buckets;
        let ghost old_cells = replace(&mut self.cells, new_cells);
        self.buckets = new_buckets;
        self.cap = new_cap;
        self.tombstones = 0usize;
        dealloc_array(old_buckets, ghost old_cells, old_cap);
    }

    /// Ensures the table can hold at least `additional` more entries without exceeding max load.
    ///
    /// Stops the program through the allocator's out-of-memory exit when the table for
    /// `self.len() + additional` entries does not fit one allocation or the allocator refuses.
    pub fn reserve(&mut self, additional: usize) with Alloc
        ensures self.view() == old(self).view() && self.len() == old(self).len()
        ensures (self.capacity() as Int) > (self.len() as Int) + (additional as Int)
    {
        let required = checked_cap_add(self.len, additional);
        if self.cap >= MIN_HASHMAP_CAP
            && required < self.cap
            && self.tombstones < (self.cap - required)
            && (required + self.tombstones) <= (self.cap - (self.cap / 4usize))
        {
            return;
        }
        let new_cap = grown_table_cap(required);
        self.rehash(new_cap);
    }

    /// Drops all live entries and resets every slot to `Bucket::Empty`, preserving allocated capacity.
    pub fn clear(&mut self) with K::Drop + V::Drop
        ensures self.len() == 0usize && self.view() == Map::empty()
        ensures self.capacity() == old(self).capacity()
    {
        for i in 0usize..self.cap
            invariant self.cells.base() == self.buckets.addr() && self.cells.count() == self.cap
            invariant !self.cells.is_frozen() && self.cells.init_prefix(self.cap)
            invariant forall j in 0usize..i { self.cells.value(j) == Bucket::Empty }
        {
            let prev = self.buckets.replace_at(ghost &mut self.cells, i, Bucket::Empty);
            drop(prev);
        }
        self.len = 0usize;
        self.tombstones = 0usize;
        ghost self.model = Map::empty();
    }

    /// Visits every live `(&K, &V)` entry in table order without mutating `self`.
    pub fn for_each<effect E, F: FnMut(&K, &V) with E>(&self, mut f: F) with E + F::Drop
        requires forall k: K, v: V { self.view().get(k) == Option::Some(v) ==> f.requires(&k, &v) }
        ensures true
    {
        for i in 0usize..self.cap {
            match self.buckets.as_ref_at(ghost &self.cells, i) {
                Bucket::Occupied(k, v) => f(k, v),
                Bucket::Empty | Bucket::Tombstone => {}
            }
        }
    }
}

// ---- Standard trait implementations (hand-written; no `#[derive]` inside `std`) ---------------------

impl<K: Eq + Hash, V> Drop for HashMap<K, V> {
    effect E = Alloc + K::Drop + V::Drop;

    fn drop(self) with Alloc + K::Drop + V::Drop {
        let HashMap { buckets, cap, len: _, tombstones: _, ghost mut cells, ghost model: _ } = self;
        drop_prefix(buckets, ghost &mut cells, cap);
        dealloc_array(buckets, ghost cells, cap);
    }
}

impl<K: Eq + Hash, V> Default for HashMap<K, V> {
    fn default() -> (m: HashMap<K, V>)
        ensures m.len() == 0usize && m.view() == Map::empty()
    {
        HashMap::new()
    }
}

impl<K: Eq + Hash + Clone, V: Clone> Clone for HashMap<K, V> {
    effect E = Alloc + K::E + V::E + K::Drop + V::Drop;

    fn clone(&self) -> (c: HashMap<K, V>) with Alloc + K::E + V::E + K::Drop + V::Drop
        ensures c.view() == self.view()
    {
        if self.cap == 0usize {
            return HashMap::new();
        }
        let cap = self.cap;
        let (ptr, ghost cells) = alloc_array::<Bucket<K, V>>(cap);
        let mut buf = BucketBuf { ptr, cap, init: 0usize, ghost cells };
        while buf.init < cap
            invariant buf.cap == cap && buf.init <= cap
            invariant forall j in 0usize..buf.init {
                buf.cells.value(j) == self.cells.value(j)
            }
            decreases cap - buf.init
        {
            let cloned_slot = match self.buckets.as_ref_at(ghost &self.cells, buf.init) {
                Bucket::Empty => Bucket::Empty,
                Bucket::Tombstone => Bucket::Tombstone,
                Bucket::Occupied(k, v) => Bucket::Occupied(k.clone(), v.clone()),
            };
            buf.ptr.write_at(ghost &mut buf.cells, buf.init, cloned_slot);
            buf.init += 1usize;
        }
        let BucketBuf { ptr: out_buckets, cap: out_cap, init: _, ghost cells: out_cells } = buf;
        HashMap {
            buckets: out_buckets,
            cap: out_cap,
            len: self.len,
            tombstones: self.tombstones,
            ghost cells: out_cells,
            ghost model: self.model,
        }
    }
}

impl<K: Eq + Hash, V: Eq> Eq for HashMap<K, V> {
    open fn eq(&self, other: &HashMap<K, V>) -> (eq: bool)
        ensures eq <==> (self.view() == other.view())
    {
        if self.len != other.len {
            return false;
        }
        for i in 0usize..self.cap
            invariant forall j in 0usize..i {
                match self.cells.value(j) {
                    Bucket::Occupied(k, v) => other.view().get(k) == Option::Some(v),
                    Bucket::Empty | Bucket::Tombstone => true,
                }
            }
        {
            match self.buckets.as_ref_at(ghost &self.cells, i) {
                Bucket::Occupied(k, v) => match other.get(k) {
                    Option::Some(ov) => {
                        if !v.eq(ov) {
                            return false;
                        }
                    }
                    Option::None => return false,
                },
                Bucket::Empty | Bucket::Tombstone => {}
            }
        }
        true
    }
    law eq_spec(a, b) by crush([HashMap::eq, Map::ext, V::eq_spec]);
}

impl<K: Eq + Hash, V> Index<&K> for HashMap<K, V> {
    type Output = V;

    open(pub) fn index_ok(&self, k: &K) -> (ok: bool)
        ensures ok <==> self.view().contains_key(*k)
    {
        self.contains_key(k)
    }

    fn index(&self, k: &K) -> (v: &V)
        ensures self.view().get(*k) == Option::Some(*v)
    {
        match self.get(k) {
            Option::Some(v) => v,
            Option::None => unreachable(),
        }
    }
}

// ---- `HashMap<K, V>` lookup and algebraic laws ------------------------------------------------------

/// `HashMap::new()` has empty `Map` view and length `0`.
#[simp]
pub law hashmap_new_empty<K: Eq + Hash, V>()
    ensures HashMap::<K, V>::new().view() == Map::empty() && HashMap::<K, V>::new().len() == 0usize
    by crush([HashMap::new::body]);

/// Looking up any key in `HashMap::new()` returns `Option::None`.
#[simp]
pub law hashmap_new_get<K: Eq + Hash, V>(k: K)
    ensures HashMap::<K, V>::new().get(&k) == Option::None
    by crush([HashMap::new::body, HashMap::get::body, Map::get_empty]);

/// `m.len()` always equals `m.view().len()`.
#[simp]
pub law hashmap_len_eq_view_len<K: Eq + Hash, V>(m: &HashMap<K, V>)
    ensures (m.len() as Nat) == m.view().len()
    by crush([HashMap::len::body]);

/// `m.get(&k)` is `Option::Some` iff `m.contains_key(&k)`.
pub law hashmap_get_iff_contains<K: Eq + Hash, V>(m: &HashMap<K, V>, k: &K)
    ensures m.get(k).is_some() == m.contains_key(k)
    by crush([HashMap::contains_key::body]);

/// Lookup of the inserted key in the updated view returns `Option::Some(v)`.
#[simp]
pub law hashmap_view_insert_same<K: Eq + Hash, V>(m: &HashMap<K, V>, k: K, v: V)
    ensures m.view().insert(k, v).get(k) == Option::Some(v)
    by simp([Map::get_insert_same]);

/// Lookup of a distinct key in the updated view is unchanged by `insert`.
#[simp]
pub law hashmap_view_insert_other<K: Eq + Hash, V>(m: &HashMap<K, V>, k1: K, k2: K, v: V)
    requires k1 != k2
    ensures m.view().insert(k1, v).get(k2) == m.view().get(k2)
    by simp([Map::get_insert_other]);

/// Lookup of the removed key in the updated view returns `Option::None`.
#[simp]
pub law hashmap_view_remove_same<K: Eq + Hash, V>(m: &HashMap<K, V>, k: K)
    ensures m.view().remove(k).get(k) == Option::None
    by simp([Map::get_remove_same]);

/// Lookup of a distinct key in the updated view is unchanged by `remove`.
#[simp]
pub law hashmap_view_remove_other<K: Eq + Hash, V>(m: &HashMap<K, V>, k1: K, k2: K)
    requires k1 != k2
    ensures m.view().remove(k1).get(k2) == m.view().get(k2)
    by simp([Map::get_remove_other]);

/// `probe_index(k, cap, step)` always lies strictly below `cap`.
#[simp]
pub law probe_index_in_bounds<K: Hash>(k: K, cap: Nat, step: Nat)
    requires cap > 0
    ensures probe_index(k, cap, step) < cap
    by crush([probe_index]);
