//! Canonical finite-domain ghost map `Map<K, V>` (`std/spec/map.tl`).
//!
//! Pure mathematical partial map with finite domain, backing `HashMap<K, V>::view()` and other
//! associative container specifications. A
//! `Map<K, V>` pairs `lookup: ghost fn(K) -> Option<V>` with its finite domain `keys_set: Set<K>`
//! tied by invariant `keys_set.contains(k) == lookup(k).is_some()`. Extensionality `Map::ext`
//! (`#[ext]`) follows from `fun_ext` (`Quot.sound`) and `Set::ext`, with zero `Classical.choice`.

use crate::spec::set::{Set, fun_ext};
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::usize;
use lang::option::Option;
use lang::seq::Seq;
use lang::trap::unreachable;
use tactics_api::attrs::{elim, ext, simp};

/// Canonical finite-domain partial map from `K` to `V`.
///
/// Fields are private so the domain-synchronization invariant holds across module boundaries.
pub ghost struct Map<K, V> {
    lookup: ghost fn(K) -> Option<V>,
    keys_set: Set<K>,
} invariant {
    forall k: K { self.keys_set.contains(k) == (self.lookup)(k).is_some() }
}

impl<K, V> Copy for Map<K, V> {
    open(pub) fn copy(&self) -> (r: Map<K, V>)
        ensures r == *self
    {
        *self
    }
}

impl<K, V> Map<K, V> {
    /// The empty map with no key bindings.
    pub open(pub) fn empty() -> (m: Map<K, V>)
        ensures m.len() == 0 && m.dom() == Set::empty() && forall k: K { m.get(k) == Option::None }
    {
        Map {
            lookup: |_| Option::None,
            keys_set: Set::empty(),
        }
    }

    /// Total lookup returning `Option::Some(v)` when `k` is mapped to `v`, or `Option::None` otherwise.
    pub open(pub) fn get(self, k: K) -> Option<V> {
        (self.lookup)(k)
    }

    /// Partial lookup `m[k]` returning the mapped value under `self.contains_key(k)`.
    pub open(pub) fn index_at(self, k: K) -> (v: V)
        requires self.contains_key(k)
        ensures self.get(k) == Option::Some(v)
    {
        match (self.lookup)(k) {
            Option::Some(v) => v,
            Option::None => unreachable(),
        }
    }

    /// Decidable key-presence predicate.
    pub open(pub) fn contains_key(self, k: K) -> (b: bool)
        ensures b == self.get(k).is_some()
    {
        (self.lookup)(k).is_some()
    }

    /// Finite domain set of keys present in `self`.
    pub open(pub) fn dom(self) -> (d: Set<K>)
        ensures forall k: K { d.contains(k) == self.contains_key(k) }
    {
        self.keys_set
    }

    /// Alias for `self.dom()`, matching the syntax rules' `m.keys()`.
    pub open(pub) fn keys(self) -> (d: Set<K>)
        ensures d == self.dom()
    {
        self.keys_set
    }

    /// Number of key-value entries in `self` (`|self.dom()|`).
    pub open(pub) fn len(self) -> (n: Nat)
        ensures n == self.dom().card()
    {
        self.keys_set.card()
    }

    /// Whether `self` contains zero bindings.
    pub open(pub) fn is_empty(self) -> (b: bool)
        ensures b <==> (self.len() == 0)
    {
        self.keys_set.is_empty()
    }

    /// Right-biased union of two maps: keys in `other` override bindings in `self`.
    pub open(pub) fn union_prefer_right(self, other: Map<K, V>) -> (m: Map<K, V>)
        ensures m.dom() == self.dom().union(other.dom())
        ensures forall k: K {
            m.get(k) == (match other.get(k) {
                Option::Some(v) => Option::Some(v),
                Option::None => self.get(k),
            })
        }
    {
        Map {
            lookup: |k| match (other.lookup)(k) {
                Option::Some(v) => Option::Some(v),
                Option::None => (self.lookup)(k),
            },
            keys_set: self.keys_set.union(other.keys_set),
        }
    }

    /// Restricts `self` to bindings whose keys lie in `keep`.
    pub open(pub) fn restrict(self, keep: Set<K>) -> (m: Map<K, V>)
        ensures m.dom() == self.dom().inter(keep)
        ensures forall k: K { m.get(k) == (if keep.contains(k) { self.get(k) } else { Option::None }) }
    {
        Map {
            lookup: |k| if keep.contains(k) { (self.lookup)(k) } else { Option::None },
            keys_set: self.keys_set.inter(keep),
        }
    }

    /// Transforms every mapped value by `f` while preserving the domain.
    pub open(pub) fn map_values<W>(self, f: ghost fn(V) -> W) -> (m: Map<K, W>)
        ensures m.dom() == self.dom()
        ensures forall k: K {
            m.get(k) == (match self.get(k) {
                Option::Some(v) => Option::Some(f(v)),
                Option::None => Option::None,
            })
        }
    {
        Map {
            lookup: |k| match (self.lookup)(k) {
                Option::Some(v) => Option::Some(f(v)),
                Option::None => Option::None,
            },
            keys_set: self.keys_set,
        }
    }

    /// Submap relation: every binding of `self` agrees with `other`.
    pub open(pub) fn submap(self, other: Map<K, V>) -> Prop {
        forall k: K { self.contains_key(k) ==> (other.get(k) == self.get(k)) }
    }

    /// Map extensionality: maps with identical `get(k)` at every key `k` are equal.
    #[ext]
    pub law ext(a: Map<K, V>, b: Map<K, V>)
        requires same: forall k: K { a.get(k) == b.get(k) }
        ensures a == b
    {
        assert lookup_eq: a.lookup == b.lookup by {
            assert pw: forall k: K { (a.lookup)(k) == (b.lookup)(k) } by crush([Map::get, same]);
            by fun_ext(a.lookup, b.lookup)
        };
        assert dom_eq: a.keys_set == b.keys_set by crush([Set::ext, Map::get, same]);
        by crush([lookup_eq, dom_eq])
    }

    /// Looking up any key in `Map::empty()` returns `Option::None`.
    #[simp]
    pub law get_empty(k: K)
        ensures Map::<K, V>::empty().get(k) == Option::None
        by simp([Map::empty, Map::get]);

    /// `Map::empty()` contains no key.
    #[simp]
    pub law contains_key_empty(k: K)
        ensures !Map::<K, V>::empty().contains_key(k)
        by simp([Map::empty, Map::contains_key]);

    /// The domain of `Map::empty()` is `Set::empty()`.
    #[simp]
    pub law dom_empty()
        ensures Map::<K, V>::empty().dom() == Set::empty()
        by simp([Map::empty, Map::dom]);

    /// The length of `Map::empty()` is `0`.
    #[simp]
    pub law len_empty()
        ensures Map::<K, V>::empty().len() == 0
        by simp([Map::empty, Map::len, Set::card_empty]);

    /// `m.is_empty()` holds iff `m == Map::empty()`.
    #[simp]
    pub law is_empty_iff_eq_empty(m: Map<K, V>)
        ensures m.is_empty() <==> m == Map::empty()
        by crush([Map::is_empty, Map::empty, Map::ext, Set::is_empty_iff_eq_empty]);

    /// `contains_key(k)` is equivalent to `get(k).is_some()`.
    #[simp]
    pub law contains_key_def(m: Map<K, V>, k: K)
        ensures m.contains_key(k) == m.get(k).is_some()
        by simp([Map::contains_key, Map::get]);

    /// `dom().contains(k)` agrees with `contains_key(k)`.
    #[simp]
    pub law dom_contains(m: Map<K, V>, k: K)
        ensures m.dom().contains(k) == m.contains_key(k)
        by crush([Map::dom, Map::contains_key]);

    /// `keys()` is definitionally equal to `dom()`.
    #[simp]
    pub law keys_eq_dom(m: Map<K, V>)
        ensures m.keys() == m.dom()
        by simp([Map::keys, Map::dom]);

    /// `m.get(k) == Option::Some(v)` implies `m.contains_key(k)` and `m.index_at(k) == v`.
    #[elim]
    pub law get_some_elim(m: Map<K, V>, k: K, v: V)
        requires m.get(k) == Option::Some(v)
        ensures m.contains_key(k) && m.index_at(k) == v
        by crush([Map::contains_key, Map::index_at, Map::get]);

    /// Lookup over `union_prefer_right`.
    #[simp]
    pub law get_union_prefer_right(a: Map<K, V>, b: Map<K, V>, k: K)
        ensures a.union_prefer_right(b).get(k)
            == (match b.get(k) {
                Option::Some(v) => Option::Some(v),
                Option::None => a.get(k),
            })
        by simp([Map::union_prefer_right, Map::get]);

    /// Domain of `union_prefer_right`.
    #[simp]
    pub law dom_union_prefer_right(a: Map<K, V>, b: Map<K, V>)
        ensures a.union_prefer_right(b).dom() == a.dom().union(b.dom())
        by simp([Map::union_prefer_right, Map::dom]);

    /// Lookup over `restrict`.
    #[simp]
    pub law get_restrict(m: Map<K, V>, keep: Set<K>, k: K)
        ensures m.restrict(keep).get(k) == (if keep.contains(k) { m.get(k) } else { Option::None })
        by simp([Map::restrict, Map::get]);

    /// Domain of `restrict`.
    #[simp]
    pub law dom_restrict(m: Map<K, V>, keep: Set<K>)
        ensures m.restrict(keep).dom() == m.dom().inter(keep)
        by simp([Map::restrict, Map::dom]);

    /// Lookup over `map_values`.
    #[simp]
    pub law get_map_values<W>(m: Map<K, V>, f: ghost fn(V) -> W, k: K)
        ensures m.map_values(f).get(k)
            == (match m.get(k) {
                Option::Some(v) => Option::Some(f(v)),
                Option::None => Option::None,
            })
        by simp([Map::map_values, Map::get]);

    /// `submap` is reflexive.
    #[simp]
    pub law submap_refl(m: Map<K, V>)
        ensures m.submap(m)
        by crush([Map::submap]);

    /// `submap` is transitive.
    pub law submap_trans(a: Map<K, V>, b: Map<K, V>, c: Map<K, V>)
        requires a.submap(b) && b.submap(c)
        ensures a.submap(c)
        by crush([Map::submap, Map::contains_key_def]);

    /// `submap` is antisymmetric.
    pub law submap_antisym(a: Map<K, V>, b: Map<K, V>)
        requires a.submap(b) && b.submap(a)
        ensures a == b
        by crush([Map::submap, Map::ext, Map::contains_key_def]);

    /// `a.submap(b)` implies `a.dom().subset(b.dom())` and `a.len() <= b.len()`.
    pub law submap_len_le(a: Map<K, V>, b: Map<K, V>)
        requires a.submap(b)
        ensures a.dom().subset(b.dom()) && a.len() <= b.len()
        by crush([Map::submap, Map::len, Map::dom_contains, Set::subset_iff, Set::card_subset_le]);
}

impl<K: Eq, V> Map<K, V> {
    /// Singleton map `{k |-> v}`.
    pub open(pub) fn singleton(k: K, v: V) -> (m: Map<K, V>)
        ensures m.len() == 1 && m.get(k) == Option::Some(v)
    {
        Map::empty().insert(k, v)
    }

    /// Pure insertion `self[k := v]`.
    pub open(pub) fn insert(self, k: K, v: V) -> (m: Map<K, V>)
        ensures m.get(k) == Option::Some(v)
        ensures forall k2: K { k2 != k ==> m.get(k2) == self.get(k2) }
        ensures m.dom() == self.dom().insert(k)
    {
        Map {
            lookup: |x| if x == k { Option::Some(v) } else { (self.lookup)(x) },
            keys_set: self.keys_set.insert(k),
        }
    }

    /// Pure key removal `self \ {k}`.
    pub open(pub) fn remove(self, k: K) -> (m: Map<K, V>)
        ensures m.get(k) == Option::None
        ensures forall k2: K { k2 != k ==> m.get(k2) == self.get(k2) }
        ensures m.dom() == self.dom().remove(k)
    {
        Map {
            lookup: |x| if x == k { Option::None } else { (self.lookup)(x) },
            keys_set: self.keys_set.remove(k),
        }
    }

    /// Builds a `Map<K, V>` by inserting association pairs left to right (later duplicates win).
    pub open(pub) fn from_entries(xs: Seq<(K, V)>) -> Map<K, V>
        decreases xs.len()
    {
        if xs.len() == 0 {
            Map::empty()
        } else {
            let last = xs.index_at(xs.len() - 1);
            Map::from_entries(xs.subrange(0, xs.len() - 1)).insert(last.0, last.1)
        }
    }

    /// Builds a `Map<K, V>` from a fixed array of `(key, value)` pairs.
    pub open(pub) fn from<const N: usize>(xs: [(K, V); N]) -> Map<K, V> {
        Map::from_entries(Seq::from::<N>(xs))
    }

    /// Lookup in a singleton map `{k |-> v}`.
    #[simp]
    pub law get_singleton(k: K, v: V, k2: K)
        ensures Map::singleton(k, v).get(k2) == (if k2 == k { Option::Some(v) } else { Option::None })
        by simp([Map::singleton, Map::get_insert, Map::get_empty]);

    /// Domain of a singleton map `{k |-> v}` is `Set::singleton(k)`.
    #[simp]
    pub law dom_singleton(k: K, v: V)
        ensures Map::singleton(k, v).dom() == Set::singleton(k)
        by crush([Map::singleton, Map::dom_insert, Map::dom_empty, Set::ext, Set::contains_insert, Set::contains_empty, Set::contains_singleton]);

    /// `Map::from_entries` on the empty sequence yields `Map::empty()`.
    #[simp]
    pub law from_entries_empty()
        ensures Map::<K, V>::from_entries(Seq::empty()) == Map::empty()
        by simp([Map::from_entries]);

    /// `Map::from_entries(xs.push((k, v))) == Map::from_entries(xs).insert(k, v)`.
    #[simp]
    pub law from_entries_push(xs: Seq<(K, V)>, k: K, v: V)
        ensures Map::from_entries(xs.push((k, v))) == Map::from_entries(xs).insert(k, v)
        by crush([Map::from_entries, Seq::push, Seq::len_push]);

    /// Lookup at the inserted key returns `Option::Some(v)`.
    #[simp]
    pub law get_insert_same(m: Map<K, V>, k: K, v: V)
        ensures m.insert(k, v).get(k) == Option::Some(v)
        by simp([Map::insert, Map::get]);

    /// Lookup at a distinct key is unchanged by `insert`.
    #[simp]
    pub law get_insert_other(m: Map<K, V>, k1: K, k2: K, v: V)
        requires k1 != k2
        ensures m.insert(k1, v).get(k2) == m.get(k2)
        by simp([Map::insert, Map::get]);

    /// Combined lookup-over-insert rewrite rule.
    pub law get_insert(m: Map<K, V>, k1: K, k2: K, v: V)
        ensures m.insert(k1, v).get(k2) == (if k2 == k1 { Option::Some(v) } else { m.get(k2) })
        by simp([Map::insert, Map::get]);

    /// Lookup at the removed key returns `Option::None`.
    #[simp]
    pub law get_remove_same(m: Map<K, V>, k: K)
        ensures m.remove(k).get(k) == Option::None
        by simp([Map::remove, Map::get]);

    /// Lookup at a distinct key is unchanged by `remove`.
    #[simp]
    pub law get_remove_other(m: Map<K, V>, k1: K, k2: K)
        requires k1 != k2
        ensures m.remove(k1).get(k2) == m.get(k2)
        by simp([Map::remove, Map::get]);

    /// Combined lookup-over-remove rewrite rule.
    pub law get_remove(m: Map<K, V>, k1: K, k2: K)
        ensures m.remove(k1).get(k2) == (if k2 == k1 { Option::None } else { m.get(k2) })
        by simp([Map::remove, Map::get]);

    /// `contains_key` after `insert`.
    #[simp]
    pub law contains_key_insert(m: Map<K, V>, k1: K, k2: K, v: V)
        ensures m.insert(k1, v).contains_key(k2) == (k2 == k1 || m.contains_key(k2))
        by crush([Map::insert, Map::contains_key]);

    /// `contains_key` after `remove`.
    #[simp]
    pub law contains_key_remove(m: Map<K, V>, k1: K, k2: K)
        ensures m.remove(k1).contains_key(k2) == (k2 != k1 && m.contains_key(k2))
        by crush([Map::remove, Map::contains_key]);

    /// `index_at` after `insert` at the same key.
    #[simp]
    pub law index_at_insert_same(m: Map<K, V>, k: K, v: V)
        ensures m.insert(k, v).index_at(k) == v
        by crush([Map::insert, Map::index_at]);

    /// `index_at` after `insert` at a distinct present key.
    #[simp]
    pub law index_at_insert_other(m: Map<K, V>, k1: K, k2: K, v: V)
        requires k1 != k2 && m.contains_key(k2)
        ensures m.insert(k1, v).index_at(k2) == m.index_at(k2)
        by crush([Map::insert, Map::index_at]);

    /// Domain after `insert`.
    #[simp]
    pub law dom_insert(m: Map<K, V>, k: K, v: V)
        ensures m.insert(k, v).dom() == m.dom().insert(k)
        by simp([Map::insert, Map::dom]);

    /// Domain after `remove`.
    #[simp]
    pub law dom_remove(m: Map<K, V>, k: K)
        ensures m.remove(k).dom() == m.dom().remove(k)
        by simp([Map::remove, Map::dom]);

    /// Entry count after `insert`.
    #[simp]
    pub law len_insert(m: Map<K, V>, k: K, v: V)
        ensures m.insert(k, v).len() == (if m.contains_key(k) { m.len() } else { m.len() + 1 })
        by crush([Map::len, Map::dom_insert, Map::dom_contains, Set::card_insert]);

    /// Entry count after `remove`.
    #[simp]
    pub law len_remove(m: Map<K, V>, k: K)
        ensures m.remove(k).len() == (if m.contains_key(k) { m.len().saturating_sub(1) } else { m.len() })
        by crush([Map::len, Map::dom_remove, Map::dom_contains, Set::card_remove]);

    /// Inserting the same key twice keeps only the later value.
    #[simp]
    pub law insert_overwrite(m: Map<K, V>, k: K, v1: V, v2: V)
        ensures m.insert(k, v1).insert(k, v2) == m.insert(k, v2)
        by crush([Map::ext, Map::get_insert]);

    /// Inserting distinct keys commutes.
    pub law insert_insert_comm(m: Map<K, V>, k1: K, v1: V, k2: K, v2: V)
        requires k1 != k2
        ensures m.insert(k1, v1).insert(k2, v2) == m.insert(k2, v2).insert(k1, v1)
        by crush([Map::ext, Map::get_insert]);

    /// Inserting then removing the same key equals removing it.
    #[simp]
    pub law remove_insert_same(m: Map<K, V>, k: K, v: V)
        ensures m.insert(k, v).remove(k) == m.remove(k)
        by crush([Map::ext, Map::get_insert, Map::get_remove]);

    /// Inserting `k1` and removing distinct `k2` commute.
    pub law remove_insert_comm(m: Map<K, V>, k1: K, v: V, k2: K)
        requires k1 != k2
        ensures m.insert(k1, v).remove(k2) == m.remove(k2).insert(k1, v)
        by crush([Map::ext, Map::get_insert, Map::get_remove]);

    /// Removing an absent key leaves `m` unchanged.
    #[simp]
    pub law remove_absent(m: Map<K, V>, k: K)
        requires !m.contains_key(k)
        ensures m.remove(k) == m
        by crush([Map::ext, Map::get_remove, Map::contains_key_def]);

    /// Re-inserting an existing key's own value leaves `m` unchanged.
    #[simp]
    pub law insert_get_self(m: Map<K, V>, k: K, v: V)
        requires m.get(k) == Option::Some(v)
        ensures m.insert(k, v) == m
        by crush([Map::ext, Map::get_insert]);
}
