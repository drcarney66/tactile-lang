//! std's `Vec<T>` and an open-addressing `HashMap<K, V>` over raw pointers and linear tokens: a design exercise.
//! `// NO-TACTIC:` marks a mathematical step no built-in tactic closes unprompted.
#![auto(std::spec::seq, std::spec::map, std::num)]

use std::{
    alloc::{self, Alloc},
    hash::{FxHasher, Hash, Hasher},
    mem, num,
    ptr::{self, PointsTo, PointsToArray},
    spec::Map,
};

// Assumed std items.
// - `PointsTo<T>`: `addr()`, `is_init()`, `value()`.
// - `PointsToArray<T>`: `base()`, `count()`, `elem_addr(i)`, `is_init(i)`, `value(i)`, `prefix(n)`, `init_prefix(n)`
//   (cells `0..n` hold values, `n..count()` none), ghost constructor `empty(base)`, and two-state in-place
//   `take(&mut self, i) -> PointsTo<T>` / `put(&mut self, i, cell)` (contracts stated with `old(self)`).
// - `std::ptr` (token marked `ghost`, first after receiver): `as_ref_at(ghost &cells, i)`, `take_at(ghost &mut cells, i)`
//   (moves a non-`Copy` value out, leaving cell `i` uninitialized), `write_at(ghost &mut cells, i, x)`,
//   `replace_at(ghost &mut cells, i, x)`, `move_nonoverlapping(ghost &mut src, ghost &mut dst, dst_ptr, n)`, and
//   single-cell `write(ghost &mut cell, x)` / `with_mut(ghost &mut cell, f)`.
// - `std::alloc`: `Alloc` effect (byte-level non-generic operations; handler exits OOM via `exit_oom`)
//   and typed wrappers `alloc::alloc_array::<T>(n) -> (p: *mut T, ghost cells: PointsToArray<T>)` (ensuring
//   `cells.base() == p.addr() && cells.count() == n && cells.init_prefix(0)` and
//   `n * size_of::<T>().max(1) <= isize::MAX`) and `alloc::dealloc_array(p, ghost cells, n)` (covered pointer first,
//   then token).
// - `num::and_mask_is_mod(x, m, n)`: `(x & m) == x % n` for `m == n - 1`, `n` a power of two.

/// Puts an initialized `cell` back into slot `i < len`, restoring `init_prefix(len)` (`old` on a `ghost fn`).
ghost fn put_init<T>(cells: &mut PointsToArray<T>, len: usize, i: usize, cell: PointsTo<T>)
    requires i < len && len <= cells.count() && !cells.is_init(i)
    requires cell.addr() == cells.elem_addr(i) && cell.is_init()
    requires forall j in 0..cells.count() { j != i ==> cells.is_init(j) == (j < len) }
    ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && cells.init_prefix(len)
    ensures cells.value(i) == cell.value()
    ensures forall j in 0..len { j != i ==> cells.value(j) == old(cells).value(j) }
{
    cells.put(i, cell);
}

// ---------------------------------------------------------------------------------------------------------------- Vec

/// A growable array: `len` values at `ptr`, then `cap - len` empty cells.
pub struct Vec<T> {
    ptr: *mut T,
    cap: usize,
    len: usize,
    ghost cells: PointsToArray<T>,                         // linear; `drop` gives it back to the allocator
} invariant layout: {
    self.cells.base() == self.ptr.addr() && self.cells.count() == self.cap
    && self.cap * size_of::<T>().max(1) <= isize::MAX      // exact in a spec, so `cap * 2` fits
} invariant init: {
    self.len <= self.cap && self.cells.init_prefix(self.len)
}

impl<T> View for Vec<T> {
    ghost type V = Seq<T>;
    ghost fn view(&self) -> Seq<T> { self.cells.prefix(self.len) }
}

impl<T> Vec<T> {
    /// An empty vector; it allocates nothing. Three stores.
    pub fn new() -> (v: Vec<T>)
        ensures v.view() == Seq::empty()
    {
        let p = ptr::dangling_mut::<T>();
        Vec { ptr: p, cap: 0, len: 0, ghost cells: PointsToArray::empty(p.addr()) }
    }

    /// One load.
    pub fn len(&self) -> (n: usize)
        ensures n == self.view().len()
    {
        self.len
    }

    /// A compare, a store and an add; when full, one `grow` first.
    pub fn push(&mut self, x: T) with Alloc
        ensures self.view() == old(self).view().push(x)
    {
        if self.len == self.cap { self.grow(); }
        self.ptr.add(self.len).write(ghost &mut self.cells[self.len], x);    // ghost index place: take, defer put, call
        self.len += 1;
    }

    /// A compare, a subtract and a load.
    pub fn pop(&mut self) -> (r: Option<T>)
        ensures {
            let s = old(self).view();
            match r {
                Some(x) => s.len() > 0 && x == s[s.len() - 1] && self.view() == s[..s.len() - 1],
                None => s.len() == 0 && self.view() == s,
            }
        }
    {
        if self.len == 0 { return None; }
        self.len -= 1;
        Some(self.ptr.take_at(ghost &mut self.cells, self.len))
    }

    /// Removes element `i` and moves the last element into its place. Two loads and a store.
    pub fn swap_remove(&mut self, i: usize) -> (x: T)
        requires i < self.len()
        ensures { let s = old(self).view(); x == s[i] && self.view() == s.set(i, s[s.len() - 1])[..s.len() - 1] }
    {
        let x = self.ptr.take_at(ghost &mut self.cells, i);
        self.len -= 1;
        if i < self.len {
            let last = self.ptr.take_at(ghost &mut self.cells, self.len);
            self.ptr.write_at(ghost &mut self.cells, i, last);
        }
        x
    }

    /// Runs `f` on element `i` in place and returns `f`'s exec result `R`.
    /// `f`'s cost only; the token steps emit nothing, and `defer` restores the cell on `ctl` abort exits too.
    pub fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, i: usize, f: F) -> (r: R) with E
        requires i < self.len() && f.requires(self.view()[i])
        ensures self.len() == old(self).len()
        ensures f.ensures(old(self).view()[i], self.view()[i], r) && self.view() == old(self).view().set(i, self.view()[i])
    {
        let ghost mut cell = self.cells.take(i);
        defer {
            ghost {
                put_init(&mut self.cells, self.len, i, cell);
                Seq::ext(self.view(), old(self).view().set(i, self.view()[i]));
            }
        }
        self.ptr.add(i).with_mut(ghost &mut cell, f)
    }

    /// Doubles the capacity (4 at first) and moves the values to the new cells.
    /// One allocation, a bulk move of `len` values and one deallocation.
    fn grow(&mut self) with Alloc
        requires self.invariant() && self.len == self.cap
        ensures self.invariant() && self.len < self.cap && self.view() == old(self).view()
    {
        let new_cap = if self.cap == 0 { 4 } else { self.cap * 2 };
        let (p, ghost mut cells) = alloc::alloc_array::<T>(new_cap);
        self.ptr.move_nonoverlapping(ghost &mut self.cells, ghost &mut cells, p, self.len);
        let ghost old_cells = mem::replace(&mut self.cells, cells);
        let old_ptr = mem::replace(&mut self.ptr, p);
        alloc::dealloc_array(old_ptr, ghost old_cells, self.cap);
        self.cap = new_cap;
    }
}

impl<T> Index<usize> for Vec<T> {
    type Output = T;
    open(pub) fn index_ok(&self, i: usize) -> bool { i < self.len() }
    fn index(&self, i: usize) -> (r: &T)
        ensures *r == self.view()[i]
    {
        self.ptr.as_ref_at(ghost &self.cells, i)
    }
}

impl<T> IndexMut<usize> for Vec<T> {
    fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, i: usize, f: F) -> (r: R) with E
        ensures self.len() == old(self).len() && self.view() == old(self).view().set(i, self.view()[i])
    {
        Vec::update(self, i, f)
    }
}

impl<T> Drop for Vec<T> {
    effect E = Alloc + T::Drop;
    /// The values' drops (`T::Drop`), then one call into the allocator.
    fn drop(self) with Alloc + T::Drop {
        let Vec { ptr, cap, len, ghost mut cells } = self;
        for i in 0..len
            invariant cells.base() == ptr.addr() && cells.count() == cap && len <= cap
            invariant forall j in 0..cap { cells.is_init(j) == (i <= j && j < len) }
        {
            drop(ptr.take_at(ghost &mut cells, i));
        }
        alloc::dealloc_array(ptr, ghost cells, cap);
    }
}

/// Place sugar over `IndexMut::update` returning exec `R`: `stacks[from].pop()` has type `Option<T>`.
pub fn pop_from<T>(stacks: &mut Vec<Vec<T>>, from: usize) -> (top: Option<T>)
    requires from < stacks.len()
    ensures stacks.len() == old(stacks).len()
    ensures match top {
        Some(x) => old(stacks).view()[from].len() > 0
            && stacks.view()[from].view().push(x) == old(stacks).view()[from].view(),
        None => old(stacks).view()[from].len() == 0 && stacks.view()[from].view() == Seq::empty(),
    }
{
    stacks[from].pop()
}

/// For clients: `swap_remove` keeps the elements, in another order.
pub law swap_remove_perm<T>(s: Seq<T>, i: usize)
    requires i < s.len()
    ensures s.set(i, s[s.len() - 1])[..s.len() - 1].push(s[i]).is_perm(s)
{
    calc {
        s.set(i, s[s.len() - 1])[..s.len() - 1].push(s[i]);
        == s.swap(i, s.len() - 1) by crush([Seq::ext]);
        .is_perm(s) by Seq::swap_is_perm(s, i, s.len() - 1);
    }
}

// ------------------------------------------------------------------------------------------------------------ HashMap

/// One slot of the table. A tombstone keeps a probe path unbroken after a `remove`.
enum Slot<K, V> { Empty, Tomb, Full(K, V) }

impl<K, V> Slot<K, V> {
    open fn is_empty(&self) -> bool { match self { Slot::Empty => true, _ => false } }
    open fn is_full(&self) -> bool { match self { Slot::Full(..) => true, _ => false } }
}

/// Slot `s` holds key `k` (module-open by default).
ghost fn holds<K: Eq, V>(s: Slot<K, V>, k: K) -> bool {
    match s { Slot::Full(j, _) => j == k, _ => false }
}

/// No two full slots hold equal keys.
ghost fn unique_keys<K: Eq, V>(s: Seq<Slot<K, V>>) -> bool {
    forall a in 0..s.len(), b in 0..s.len() { match s[b] { Slot::Full(k, _) => holds(s[a], k) ==> a == b, _ => true } }
}

/// The full slots as a map; under `unique_keys` the order of the slots does not matter.
ghost fn entries<K, V>(s: Seq<Slot<K, V>>) -> Map<K, V>
    decreases s.len()
{
    if s.len() == 0 { return Map::empty(); }
    let rest = entries(s[..s.len() - 1]);
    match s[s.len() - 1] { Slot::Full(k, v) => rest.insert(k, v), _ => rest }
}

/// FxHash with a fixed seed: a table's layout is a function of its keys.
/// A multiply and an xor per word of key.
fn hash_of<K: Hash>(k: &K) -> u64 {
    k.hash(FxHasher::new()).finish()                       // `Hash::hash` takes the hasher by value
}

/// A map with open addressing and linear probing over `cap` slots: 0 before the first insert, then a power of two,
/// at least 8. At most 7/8 of the slots are used, so every probe path ends at an `Empty` slot.
pub struct HashMap<K: Hash + Eq, V> {
    ptr: *mut Slot<K, V>,
    cap: usize,
    len: usize,                                            // full slots
    used: usize,                                           // full slots and tombstones
    ghost cells: PointsToArray<Slot<K, V>>,
} invariant layout: {
    self.cells.base() == self.ptr.addr() && self.cells.count() == self.cap && self.cells.init_prefix(self.cap)
    && self.cap <= isize::MAX && (self.cap == 0 || (self.cap.is_power_of_two() && self.cap >= 8))
} invariant load: {
    self.len == entries(self.slots()).len() && self.len <= self.used && self.used <= self.cap - self.cap / 8
    && self.used == self.cap - self.slots().count(Slot::Empty)
} invariant probe: {
    unique_keys(self.slots())
    && forall j in 0..self.cap { match self.slot(j) { Slot::Full(k, _) => self.reachable(k, j), _ => true } }
}

impl<K: Hash + Eq, V> View for HashMap<K, V> {
    ghost type V = Map<K, V>;                              // `View::V` beside the parameter `V`
    ghost fn view(&self) -> Map<K, V> { entries(self.slots()) }
}

impl<K: Hash + Eq, V> HashMap<K, V> {
    ghost fn slots(&self) -> Seq<Slot<K, V>> { self.cells.prefix(self.cap) }

    ghost fn slot(&self, i: usize) -> Slot<K, V>
        requires self.cells.is_init(i)
    {
        self.cells.value(i)
    }

    /// Slot `j` is on `k`'s probe path: no `Empty` slot lies between `k`'s home and `j`.
    ghost fn reachable(&self, k: K, j: usize) -> bool
        requires self.cap > 0 && j < self.cap && self.cells.init_prefix(self.cap)
    {
        let h = self.home(&k);
        forall d in 0..(j + self.cap - h) % self.cap { !self.slot((h + d) % self.cap).is_empty() }
    }

    /// `hash_of`, a subtract and an and.
    fn home(&self, k: &K) -> (h: usize)
        requires self.cap > 0
        ensures h < self.cap by crush([num::and_le_right])
    {
        (hash_of(k) as usize) & (self.cap - 1)
    }

    /// An empty map; it allocates nothing until the first `insert`. Four stores.
    pub fn new() -> (m: HashMap<K, V>)
        ensures m.view() == Map::empty()
    {
        let p = ptr::dangling_mut::<Slot<K, V>>();
        HashMap { ptr: p, cap: 0, len: 0, used: 0, ghost cells: PointsToArray::empty(p.addr()) }
    }

    /// `find`'s probe; `&self` defaults `r`'s loan set to `self` alone, so `k` is not borrowed.
    pub fn get(&self, k: &K) -> (r: Option<&V>)
        ensures match r { Some(v) => self.view().get(*k) == Some(*v), None => !self.view().contains_key(*k) }
    {
        if self.len == 0 { return None; }
        let (found, i) = self.find(k);
        if !found { return None; }
        ghost entries_at(self.slots(), i);
        match self.ptr.as_ref_at(ghost &self.cells, i) {
            Slot::Full(_, v) => Some(v),
            _ => unreachable(),
        }
    }

    /// `find`'s probe and one store; first a `rehash` when the table is 7/8 used.
    pub fn insert(&mut self, k: K, v: V) -> (r: Option<V>) with Alloc + K::Drop + V::Drop
        ensures self.view() == old(self).view().insert(k, v)
        ensures r == old(self).view().get(k)
    {
        if self.used + 1 > self.cap - self.cap / 8 { self.rehash(); }
        let (_, i) = self.find(&k);
        ghost entries_at(self.slots(), i);
        ghost entries_set_full(self.slots(), i, k, v);         // ghost reads of `k` and `v`, before they move
        match self.ptr.replace_at(ghost &mut self.cells, i, Slot::Full(k, v)) {
            Slot::Full(_, old_v) => Some(old_v),               // the old key drops here (`K::Drop`)
            Slot::Empty => { self.len += 1; self.used += 1; None }
            Slot::Tomb => { self.len += 1; None }
        }
    }

    /// `find`'s probe and one store, a tombstone.
    pub fn remove(&mut self, k: &K) -> (r: Option<V>) with K::Drop
        ensures self.view() == old(self).view().remove(*k)
        ensures r == old(self).view().get(*k)
    {
        if self.len == 0 { return None; }
        let (found, i) = self.find(k);
        if !found { return None; }
        ghost { entries_at(self.slots(), i); entries_clear(self.slots(), i, Slot::Tomb); }
        self.len -= 1;
        match self.ptr.replace_at(ghost &mut self.cells, i, Slot::Tomb) {
            Slot::Full(_, v) => Some(v),                       // the stored key drops here (`K::Drop`)
            _ => unreachable(),
        }
    }

    /// The slot that holds `k`; else where an insert of `k` goes: the first tombstone on `k`'s probe path, or the
    /// `Empty` slot that ends it. `home`, then per probe a load and up to two compares.
    fn find(&self, k: &K) -> (found: bool, i: usize)
        requires self.invariant() && self.cap > 0
        ensures i < self.cap && self.reachable(*k, i)
        ensures found ==> holds(self.slot(i), *k)
        ensures !found ==> !self.slot(i).is_full() && !self.view().contains_key(*k)
        ensures !found ==> forall j in 0..self.cap { !holds(self.slot(j), *k) }
    {
        let mask = self.cap - 1;
        let h = self.home(k);
        let mut i = h;
        let mut free: Option<usize> = None;
        let ghost mut d: Nat = 0;
        'probe: loop
            invariant at: i < self.cap && d < self.cap && i == (h + d) % self.cap
            invariant seen: forall e in 0..d { let s = self.slot((h + e) % self.cap); !s.is_empty() && !holds(s, *k) }
            invariant first: match free {
                Some(f) => f < self.cap && self.slot(f) == Slot::Tomb && self.reachable(*k, f),
                None => true,
            }
            decreases self.cap - d
        {
            match self.ptr.as_ref_at(ghost &self.cells, i) {
                Slot::Empty => {
                    ghost { absent_past_empty(self, *k, d); entries_has(self.slots(), *k); }
                    return (false, free.unwrap_or(i));
                }
                Slot::Full(j, _) if j == k => return (true, i),
                Slot::Tomb if free.is_none() => free = Some(i),
                _ => {}
            }
            ghost run_bound(self, *k, d);                      // slot `i` is not `Empty`: `d + 1 <= used < cap`
            let next = i + 1;
            assert wrap: (next & mask) == (h + d + 1) % self.cap by {
                calc {
                    next & mask;
                    == next % self.cap by num::and_mask_is_mod(next, mask, self.cap);
                    == (h + d + 1) % self.cap by crush([at, num::mod_add_mod]);
                }
            };
            i = next & mask;
            ghost d += 1;                                      // `Nat += 1` accepts `Int` `d + 1` under `0 <= d + 1`
        }
    }

    /// Inserts a key the table does not hold, into a table with room for it; never rehashes.
    /// `find`'s probe and one store.
    fn insert_new(&mut self, k: K, v: V)
        requires self.invariant() && self.cap > 0 && self.used + 1 <= self.cap - self.cap / 8
        requires !self.view().contains_key(k)
        ensures self.invariant() && self.cap == old(self).cap && self.len == old(self).len + 1
        ensures self.used <= old(self).used + 1 && self.view() == old(self).view().insert(k, v)
    {
        let (_, i) = self.find(&k);
        ghost { entries_at(self.slots(), i); entries_set_full(self.slots(), i, k, v); }    // so `find` found nothing
        if self.ptr.replace_at(ghost &mut self.cells, i, Slot::Full(k, v)).is_empty() { self.used += 1; }
        self.len += 1;
    }

    /// Moves every entry to a table of twice the capacity (8 at first); the tombstones go.
    /// One allocation, `cap` stores, one `insert_new` per entry and one deallocation.
    fn rehash(&mut self) with Alloc + K::Drop + V::Drop
        requires self.invariant()
        ensures self.invariant() && self.view() == old(self).view()
        ensures self.cap > 0 && self.used + 1 <= self.cap - self.cap / 8
    {
        let mut fresh = Self::with_empty_slots(if self.cap == 0 { 8 } else { self.cap * 2 });
        let ghost s0 = self.slots();
        for j in 0..self.cap
            invariant moved: fresh.invariant() && fresh.cap == 2 * self.cap.max(4) && fresh.used <= fresh.len
                && fresh.view() == entries(s0[..j])
                by crush([entries, Seq::take_succ])
            invariant rest: self.cells.base() == self.ptr.addr() && self.cells.count() == self.cap
                && self.cells.init_prefix(self.cap) && forall t in 0..j { self.slot(t).is_empty() }
                && forall t in j..self.cap { self.slot(t) == s0[t] }
        {
            if let Slot::Full(k, v) = self.ptr.replace_at(ghost &mut self.cells, j, Slot::Empty) {
                ghost { entries_has(s0[..j], k); entries_prefix_len(s0, j); }  // `k` is new to `fresh`, which has room
                fresh.insert_new(k, v);
            }
        }
        mem::swap(self, &mut fresh);
        fresh.len = 0;                                         // `fresh` now holds the old cells, all `Empty`;
        fresh.used = 0;                                        // explicit `drop` owes `HashMap::invariant`
        drop(fresh);
    }

    /// `cap` slots, all `Empty`. One allocation and `cap` stores.
    fn with_empty_slots(cap: usize) -> (m: HashMap<K, V>) with Alloc
        requires cap.is_power_of_two() && cap >= 8
        ensures m.invariant() && m.cap == cap && m.len == 0 && m.used == 0
    {
        let (p, ghost mut cells) = alloc::alloc_array::<Slot<K, V>>(cap);
        for i in 0..cap
            invariant cells.base() == p.addr() && cells.count() == cap && cells.init_prefix(i)
            invariant forall j in 0..i { cells.value(j).is_empty() }
        {
            p.write_at(ghost &mut cells, i, Slot::Empty);
        }
        HashMap { ptr: p, cap, len: 0, used: 0, ghost cells }
    }
}

impl<K: Hash + Eq, V> Drop for HashMap<K, V> {
    effect E = Alloc + K::Drop + V::Drop;
    /// A load per slot, the entries' drops (`K::Drop + V::Drop`), then one call into the allocator.
    fn drop(self) with Alloc + K::Drop + V::Drop {
        let HashMap { ptr, cap, ghost mut cells, .. } = self;
        for i in 0..cap
            invariant cells.base() == ptr.addr() && cells.count() == cap
            invariant forall j in 0..cap { cells.is_init(j) == (j >= i) }
        {
            drop(ptr.take_at(ghost &mut cells, i));
        }
        alloc::dealloc_array(ptr, ghost cells, cap);
    }
}

// Laws behind the proofs above. They are private: clients reason through `view()` and `std::spec::map`'s laws
// (`get` after `insert`, and so on), which `#![auto]` enables.

/// Writing `Full(k, v)` over the slot that holds `k`, or over a slot that is not full, inserts `k`.
law entries_set_full<K: Eq, V>(s: Seq<Slot<K, V>>, i: usize, k: K, v: V)
    requires i < s.len() && (holds(s[i], k) || !s[i].is_full()) && forall j in 0..s.len() { j == i || !holds(s[j], k) }
    ensures entries(s.set(i, Slot::Full(k, v))) == entries(s).insert(k, v)
    by then(induction(s), crush([entries, Map::insert_insert_comm]));

/// Overwriting slot `i` with a slot that is not full removes the key `i` held.
law entries_clear<K: Eq, V>(s: Seq<Slot<K, V>>, i: usize, x: Slot<K, V>)
    requires i < s.len() && unique_keys(s) && !x.is_full()
    ensures entries(s.set(i, x)) == match s[i] { Slot::Full(k, _) => entries(s).remove(k), _ => entries(s) }
    by then(induction(s), crush([entries, Map::remove_insert_comm]));

/// The value `entries` gives a key is the one in its slot.
law entries_at<K: Eq, V>(s: Seq<Slot<K, V>>, i: usize)
    requires i < s.len() && unique_keys(s)
    ensures match s[i] { Slot::Full(k, v) => entries(s).get(k) == Some(v), _ => true }
    by then(induction(s), crush([entries]));

/// A key is in `entries(s)` exactly when some slot holds it.
law entries_has<K: Eq, V>(s: Seq<Slot<K, V>>, k: K)
    ensures entries(s).contains_key(k) == exists j in 0..s.len() { holds(s[j], k) }
    by then(induction(s), crush([entries]));

/// The entries before a full slot are fewer than all of them.
law entries_prefix_len<K: Eq, V>(s: Seq<Slot<K, V>>, j: usize)
    requires j < s.len() && unique_keys(s) && s[j].is_full()
    ensures entries(s[..j]).len() < entries(s).len()
    by crush([entries, entries_has, Map::len_insert]);         // NO-TACTIC: an induction over `s[j + 1..]`

/// A probe path of `d + 1` slots that are not `Empty` visits `d + 1` distinct slots, so `d + 1 <= used`.
law run_bound<K: Hash + Eq, V>(m: &HashMap<K, V>, k: K, d: Nat)
    requires m.invariant() && m.cap > 0 && d < m.cap
    requires forall e in 0..d + 1 { !m.slot((m.home(&k) + e) % m.cap).is_empty() }
    ensures d + 1 <= m.used
    by crush([Seq::count_le_injective]);                       // NO-TACTIC: pigeonhole over `e % cap`, `e <= d`

/// No slot holds `k` when `k`'s probe path meets an `Empty` slot before any slot that holds `k`.
law absent_past_empty<K: Hash + Eq, V>(m: &HashMap<K, V>, k: K, d: Nat)
    requires m.invariant() && m.cap > 0 && d < m.cap
    requires forall e in 0..d { !holds(m.slot((m.home(&k) + e) % m.cap), k) }
    requires m.slot((m.home(&k) + d) % m.cap).is_empty()
    ensures forall j in 0..m.cap { !holds(m.slot(j), k) }
    by crush([HashMap::invariant::probe, HashMap::reachable]); // NO-TACTIC: a slot past the `Empty` one is not
                                                               // `reachable`; reasoning over cyclic intervals
