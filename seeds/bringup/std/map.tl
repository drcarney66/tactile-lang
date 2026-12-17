//! bring-up open-addressing hash maps, sets, and byte interner (`seeds/bringup/std/map.tl`).
//!
//! Written strictly in the bring-up subset:
//! - zero `#[derive]`, zero `comptime`, zero effect rows;
//! - pure Tactile open-addressing linear-probing tables over `Vec` + `Fnv1a64` (`core.tl`, `vec.tl`),
//!   providing `HashMap<K, V>`, `U64Map<V>`, `U64Set`, and `StrInterner` for `compiler/front`,
//!   `compiler/elab`, `ir`, and `compiler/{inst,lower,opt,obj,link}`.

use crate::core::{
    Copy, Eq, Fnv1a64, Hash, Hasher, Option, Span, View, bytes_eq, hash_bytes_fnv1a64,
    next_power_of_two_usize, trunc_usize_to_u32, u64_to_usize,
};
use crate::vec::Vec;

/// Empty open-addressing slot tag.
pub const SLOT_EMPTY: u8 = 0u8;
/// Live occupied slot tag.
pub const SLOT_OCCUPIED: u8 = 1u8;
/// Deleted tombstone slot tag.
pub const SLOT_TOMBSTONE: u8 = 2u8;
/// Minimum non-zero power-of-two bucket table size.
pub const MIN_MAP_BUCKETS: usize = 16usize;

/// Returns `true` iff `(used + 1) * 10 > cap * 7` (70% load-factor rehash threshold).
fn needs_rehash(used: usize, cap: usize) -> bool {
    (cap == 0usize) || (((used + 1usize) * 10usize) > (cap * 7usize))
}

// ---- Generic Open-Addressing Hash Map (`HashMap<K, V>`) ---------------------------------------------

/// Open-addressing linear-probing hash map over `Copy + Eq + Hash` keys and `Copy` values.
pub struct HashMap<K, V> {
    states: Vec<u8>,
    keys: Vec<K>,
    vals: Vec<V>,
    len: usize,
    used: usize,
    empty_key: K,
    empty_val: V,
}

impl<K: Copy + Eq + Hash, V: Copy> HashMap<K, V> {
    /// Creates an empty `HashMap<K, V>` using sentinel defaults `(empty_key, empty_val)` for
    /// unpopulated backing slots.
    pub fn new(empty_key: K, empty_val: V) -> HashMap<K, V> {
        HashMap {
            states: Vec::new(),
            keys: Vec::new(),
            vals: Vec::new(),
            len: 0usize,
            used: 0usize,
            empty_key: empty_key,
            empty_val: empty_val,
        }
    }

    /// Creates an empty `HashMap<K, V>` preallocated for at least `cap` entries.
    pub fn with_capacity(cap: usize, empty_key: K, empty_val: V) -> HashMap<K, V> {
        let mut m: HashMap<K, V> = HashMap::new(empty_key, empty_val);
        let buckets: usize = next_power_of_two_usize(if cap < MIN_MAP_BUCKETS { MIN_MAP_BUCKETS } else { cap * 2usize });
        m.rehash_to(buckets);
        m
    }

    /// Number of live key-value pairs currently stored.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff `self.len() == 0usize`.
    pub fn is_empty(&self) -> bool {
        self.len == 0usize
    }

    /// Computes the 64-bit hash of `key`.
    fn hash_key(key: &K) -> u64 {
        let mut h: Fnv1a64 = Fnv1a64::new();
        key.hash(&mut h);
        h.finish()
    }

    /// Resizes the bucket table to `new_cap` (a non-zero power of two), dropping tombstones.
    fn rehash_to(&mut self, new_cap: usize)
        requires new_cap >= MIN_MAP_BUCKETS
    {
        let old_states: Vec<u8> = self.states;
        let old_keys: Vec<K> = self.keys;
        let old_vals: Vec<V> = self.vals;
        let old_cap: usize = old_states.len();

        let mut ns: Vec<u8> = Vec::with_capacity(new_cap);
        let mut nk: Vec<K> = Vec::with_capacity(new_cap);
        let mut nv: Vec<V> = Vec::with_capacity(new_cap);
        ns.push_repeat(SLOT_EMPTY, new_cap);
        nk.push_repeat(self.empty_key, new_cap);
        nv.push_repeat(self.empty_val, new_cap);

        self.states = ns;
        self.keys = nk;
        self.vals = nv;
        self.len = 0usize;
        self.used = 0usize;

        let mut i: usize = 0usize;
        while i < old_cap
            invariant i <= old_cap
            decreases old_cap - i
        {
            if old_states.get_or(i, SLOT_EMPTY) == SLOT_OCCUPIED {
                let k: K = old_keys.get_or(i, self.empty_key);
                let v: V = old_vals.get_or(i, self.empty_val);
                let _ = self.insert_no_grow(k, v);
            }
            i = i + 1usize;
        }
    }

    /// Inserts `(key, val)` assuming at least one `SLOT_EMPTY` bucket exists.
    fn insert_no_grow(&mut self, key: K, val: V) -> Option<V> {
        let cap: usize = self.states.len();
        let mask: usize = cap - 1usize;
        let start: usize = u64_to_usize(HashMap::<K, V>::hash_key(&key)) & mask;
        let mut step: usize = 0usize;
        let mut first_tomb: usize = cap;

        while step < cap
            invariant step <= cap
            decreases cap - step
        {
            let idx: usize = (start + step) & mask;
            let st: u8 = self.states.get_or(idx, SLOT_EMPTY);
            if st == SLOT_EMPTY {
                let target: usize = if first_tomb < cap { first_tomb } else { idx };
                if first_tomb >= cap {
                    self.used = self.used + 1usize;
                }
                self.states.set(target, SLOT_OCCUPIED);
                self.keys.set(target, key);
                self.vals.set(target, val);
                self.len = self.len + 1usize;
                return Option::None;
            }
            if st == SLOT_TOMBSTONE {
                if first_tomb >= cap {
                    first_tomb = idx;
                }
            } else {
                let existing: K = self.keys.get_or(idx, self.empty_key);
                if existing.eq(&key) {
                    let prev: V = self.vals.get_or(idx, self.empty_val);
                    self.vals.set(idx, val);
                    return Option::Some(prev);
                }
            }
            step = step + 1usize;
        }
        Option::None
    }

    /// Looks up `key`, returning a copy of its value if present.
    pub fn get(&self, key: &K) -> Option<V> {
        let cap: usize = self.states.len();
        if cap == 0usize {
            return Option::None;
        }
        let mask: usize = cap - 1usize;
        let start: usize = u64_to_usize(HashMap::<K, V>::hash_key(key)) & mask;
        let mut step: usize = 0usize;

        while step < cap
            invariant step <= cap
            decreases cap - step
        {
            let idx: usize = (start + step) & mask;
            let st: u8 = self.states.get_or(idx, SLOT_EMPTY);
            if st == SLOT_EMPTY {
                return Option::None;
            }
            if st == SLOT_OCCUPIED {
                let existing: K = self.keys.get_or(idx, self.empty_key);
                if existing.eq(key) {
                    return Option::Some(self.vals.get_or(idx, self.empty_val));
                }
            }
            step = step + 1usize;
        }
        Option::None
    }

    /// Returns `true` iff `key` is present in `self`.
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Inserts `(key, val)`, returning the previous value if `key` was already present.
    pub fn insert(&mut self, key: K, val: V) -> Option<V> {
        let cap: usize = self.states.len();
        if needs_rehash(self.used, cap) {
            let next_cap: usize = if cap < MIN_MAP_BUCKETS { MIN_MAP_BUCKETS } else { cap * 2usize };
            self.rehash_to(next_cap);
        }
        self.insert_no_grow(key, val)
    }

    /// Removes `key`, returning its previous value if present.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        let cap: usize = self.states.len();
        if cap == 0usize {
            return Option::None;
        }
        let mask: usize = cap - 1usize;
        let start: usize = u64_to_usize(HashMap::<K, V>::hash_key(key)) & mask;
        let mut step: usize = 0usize;

        while step < cap
            invariant step <= cap
            decreases cap - step
        {
            let idx: usize = (start + step) & mask;
            let st: u8 = self.states.get_or(idx, SLOT_EMPTY);
            if st == SLOT_EMPTY {
                return Option::None;
            }
            if st == SLOT_OCCUPIED {
                let existing: K = self.keys.get_or(idx, self.empty_key);
                if existing.eq(key) {
                    let prev: V = self.vals.get_or(idx, self.empty_val);
                    self.states.set(idx, SLOT_TOMBSTONE);
                    self.len = self.len - 1usize;
                    return Option::Some(prev);
                }
            }
            step = step + 1usize;
        }
        Option::None
    }

    /// Clears all entries while retaining allocated table capacity.
    pub fn clear(&mut self) {
        let cap: usize = self.states.len();
        let mut i: usize = 0usize;
        while i < cap
            invariant i <= cap
            decreases cap - i
        {
            self.states.set(i, SLOT_EMPTY);
            i = i + 1usize;
        }
        self.len = 0usize;
        self.used = 0usize;
    }
}

// ---- Specialized `u64`-Keyed Map & Set (`U64Map<V>`, `U64Set`) --------------------------------------

/// Fast specialized `u64 -> V` open-addressing map for IR IDs, symbols, and relocation tables.
pub struct U64Map<V> {
    inner: HashMap<u64, V>,
}

impl<V: Copy> U64Map<V> {
    /// Creates an empty `U64Map<V>`.
    pub fn new(empty_val: V) -> U64Map<V> {
        U64Map { inner: HashMap::new(0u64, empty_val) }
    }

    /// Creates an empty `U64Map<V>` preallocated for at least `cap` entries.
    pub fn with_capacity(cap: usize, empty_val: V) -> U64Map<V> {
        U64Map { inner: HashMap::with_capacity(cap, 0u64, empty_val) }
    }

    /// Number of stored mappings.
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    /// Returns `true` iff empty.
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    /// Looks up `key`.
    pub fn get(&self, key: u64) -> Option<V> {
        self.inner.get(&key)
    }

    /// Returns `true` iff `key` is mapped.
    pub fn contains(&self, key: u64) -> bool {
        self.inner.contains_key(&key)
    }

    /// Inserts `(key, val)`, returning any overwritten value.
    pub fn insert(&mut self, key: u64, val: V) -> Option<V> {
        self.inner.insert(key, val)
    }

    /// Removes `key`, returning its previous value if present.
    pub fn remove(&mut self, key: u64) -> Option<V> {
        self.inner.remove(&key)
    }

    /// Removes all entries.
    pub fn clear(&mut self) {
        self.inner.clear();
    }
}

/// Fast `u64` hash set for visited-block sets, dependency worklists, and symbol deduplication.
pub struct U64Set {
    inner: U64Map<u8>,
}

impl U64Set {
    /// Creates an empty `U64Set`.
    pub fn new() -> U64Set {
        U64Set { inner: U64Map::new(0u8) }
    }

    /// Number of elements in `self`.
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    /// Returns `true` iff `self` contains `key`.
    pub fn contains(&self, key: u64) -> bool {
        self.inner.contains(key)
    }

    /// Inserts `key`, returning `true` iff it was newly added.
    pub fn insert(&mut self, key: u64) -> bool {
        self.inner.insert(key, 1u8).is_none()
    }

    /// Removes `key`, returning `true` iff it was present.
    pub fn remove(&mut self, key: u64) -> bool {
        self.inner.remove(key).is_some()
    }

    /// Clears all elements.
    pub fn clear(&mut self) {
        self.inner.clear();
    }
}

// ---- Byte-Slice Symbol Interner (`StrInterner`) -----------------------------------------------------

/// Dense `View<u8> -> u32` interner backed by a flat byte pool and open-addressing index table.
///
/// Used by `compiler/front`, `compiler/elab`, and `compiler/obj` to map identifiers and
/// symbol spellings to compact `u32` IDs without per-string heap allocations.
pub struct StrInterner {
    pool: Vec<u8>,
    spans: Vec<Span>,
    buckets: Vec<u32>,
    occupied: Vec<u8>,
    used: usize,
}

impl StrInterner {
    /// Creates an empty `StrInterner`.
    pub fn new() -> StrInterner {
        StrInterner {
            pool: Vec::new(),
            spans: Vec::new(),
            buckets: Vec::new(),
            occupied: Vec::new(),
            used: 0usize,
        }
    }

    /// Number of distinct interned byte strings.
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    /// Returns `true` iff no strings have been interned.
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// Resolves interned symbol ID `id` back to its `View<u8>` slice in the pool.
    pub fn resolve(&self, id: u32) -> View<u8> {
        let idx: usize = id as usize;
        if idx >= self.spans.len() {
            return View::empty();
        }
        let sp: Span = self.spans.get_or(idx, Span::empty_at(0usize));
        let v: View<u8> = self.pool.as_view();
        if (sp.lo <= sp.hi) && (sp.hi <= v.len()) {
            v.subview(sp.lo, sp.hi)
        } else {
            View::empty()
        }
    }

    /// Looks up `text` without inserting it.
    pub fn lookup(&self, text: View<u8>) -> Option<u32> {
        let cap: usize = self.occupied.len();
        if cap == 0usize {
            return Option::None;
        }
        let mask: usize = cap - 1usize;
        let start: usize = u64_to_usize(hash_bytes_fnv1a64(text)) & mask;
        let mut step: usize = 0usize;

        while step < cap
            invariant step <= cap
            decreases cap - step
        {
            let idx: usize = (start + step) & mask;
            if self.occupied.get_or(idx, SLOT_EMPTY) == SLOT_EMPTY {
                return Option::None;
            }
            let sym: u32 = self.buckets.get_or(idx, 0u32);
            if bytes_eq(self.resolve(sym), text) {
                return Option::Some(sym);
            }
            step = step + 1usize;
        }
        Option::None
    }

    /// Rebuilds the hash bucket array to `new_cap` (a power of two).
    fn rehash_to(&mut self, new_cap: usize)
        requires new_cap >= MIN_MAP_BUCKETS
    {
        let mut nb: Vec<u32> = Vec::with_capacity(new_cap);
        let mut no: Vec<u8> = Vec::with_capacity(new_cap);
        nb.push_repeat(0u32, new_cap);
        no.push_repeat(SLOT_EMPTY, new_cap);

        let mask: usize = new_cap - 1usize;
        let count: usize = self.spans.len();
        let mut i: usize = 0usize;
        while i < count
            invariant i <= count
            decreases count - i
        {
            let sym: u32 = trunc_usize_to_u32(i);
            let h: u64 = hash_bytes_fnv1a64(self.resolve(sym));
            let start: usize = u64_to_usize(h) & mask;
            let mut step: usize = 0usize;
            while step < new_cap
                invariant step <= new_cap
                decreases new_cap - step
            {
                let idx: usize = (start + step) & mask;
                if no.get_or(idx, SLOT_EMPTY) == SLOT_EMPTY {
                    no.set(idx, SLOT_OCCUPIED);
                    nb.set(idx, sym);
                    step = new_cap;
                } else {
                    step = step + 1usize;
                }
            }
            i = i + 1usize;
        }

        self.buckets = nb;
        self.occupied = no;
        self.used = count;
    }

    /// Interns `text`, returning its stable dense `u32` ID.
    pub fn intern(&mut self, text: View<u8>) -> u32 {
        let cap: usize = self.occupied.len();
        if needs_rehash(self.used, cap) {
            let next_cap: usize = if cap < MIN_MAP_BUCKETS { MIN_MAP_BUCKETS } else { cap * 2usize };
            self.rehash_to(next_cap);
        }
        let table_cap: usize = self.occupied.len();
        let mask: usize = table_cap - 1usize;
        let h: u64 = hash_bytes_fnv1a64(text);
        let start: usize = u64_to_usize(h) & mask;
        let mut step: usize = 0usize;

        while step < table_cap
            invariant step <= table_cap
            decreases table_cap - step
        {
            let idx: usize = (start + step) & mask;
            if self.occupied.get_or(idx, SLOT_EMPTY) == SLOT_EMPTY {
                let lo: usize = self.pool.len();
                self.pool.extend_view(text, 0u8);
                let hi: usize = self.pool.len();
                let sym: u32 = trunc_usize_to_u32(self.spans.len());
                self.spans.push(Span { lo: lo, hi: hi });
                self.occupied.set(idx, SLOT_OCCUPIED);
                self.buckets.set(idx, sym);
                self.used = self.used + 1usize;
                return sym;
            }
            let sym: u32 = self.buckets.get_or(idx, 0u32);
            if bytes_eq(self.resolve(sym), text) {
                return sym;
            }
            step = step + 1usize;
        }
        0u32
    }
}
