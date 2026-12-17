//! Canonical finite ghost set `Set<T>` (`std/spec/set.tl`).
//!
//! Constructive finite-domain set representation strictly within `{propext, Quot.sound}` (zero
//! `Classical.choice`). A `Set<T>` pairs its
//! characteristic predicate `mem: ghost fn(T) -> bool` with its finite counting measure
//! `count_where: ghost fn(ghost fn(T) -> bool) -> Nat`, invariant-tied to a duplicate-free support
//! sequence `Seq<T>`. Both fields are uniquely determined by `contains`, so `Set::ext` (`#[ext]`)
//! follows directly from Lean `Init`'s `funext` (`Quot.sound`), while `card`, `union`, `inter`,
//! `diff`, `filter`, and decidable `subset` all have total, exact definitions without requiring
//! `T: Ord` or `Classical.choice`.

use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::usize;
use lang::seq::Seq;
use tactics_api::attrs::{elim, ext, simp};

/// Function extensionality bound to Lean 4 `Init`'s `funext` (proved from `Quot.sound` only).
#[kernel("funext")]
pub law fun_ext<A, B>(f: ghost fn(A) -> B, g: ghost fn(A) -> B)
    requires forall x: A { f(x) == g(x) }
    ensures f == g;

/// Propositional membership in a sequence `xs`: some index `i < xs.len()` holds `x`.
pub open(pub) ghost fn seq_has<T>(xs: Seq<T>, x: T) -> Prop {
    exists i: Nat { i < xs.len() && xs.index_at(i) == x }
}

/// Pairwise distinctness of all elements of `xs`.
pub open(pub) ghost fn seq_nodup<T>(xs: Seq<T>) -> Prop {
    forall i: Nat, j: Nat { (i < j && j < xs.len()) ==> xs.index_at(i) != xs.index_at(j) }
}

/// Counts elements of `xs` satisfying boolean predicate `p`.
pub open(pub) ghost fn seq_count_where<T>(xs: Seq<T>, p: ghost fn(T) -> bool) -> Nat
    decreases xs.len()
{
    if xs.len() == 0 {
        0
    } else {
        (if p(xs.index_at(0)) { 1 } else { 0 }) + seq_count_where(xs.subrange(1, xs.len()), p)
    }
}

/// Two duplicate-free sequences with the same element membership have equal `seq_count_where`
/// under every predicate `p` (purely constructive induction on `a.len()`).
law nodup_same_elems_count_where<T>(a: Seq<T>, b: Seq<T>, p: ghost fn(T) -> bool)
    requires seq_nodup(a) && seq_nodup(b)
    requires forall x: T { seq_has(a, x) <==> seq_has(b, x) }
    ensures seq_count_where(a, p) == seq_count_where(b, p)
    decreases a.len()
{
    by then(induction(a), crush([seq_nodup, seq_has, seq_count_where]))
}

/// Zero-count characterization on a duplicate-free sequence: `seq_count_where(xs, p) == 0` iff
/// every element of `xs` falsifies `p`.
law nodup_count_where_zero_iff<T>(xs: Seq<T>, p: ghost fn(T) -> bool)
    requires seq_nodup(xs)
    ensures (seq_count_where(xs, p) == 0) <==> forall i: Nat { i < xs.len() ==> !p(xs.index_at(i)) }
    decreases xs.len()
{
    by then(induction(xs), crush([seq_nodup, seq_count_where]))
}

/// Monotonicity of `seq_count_where` under pointwise predicate implication.
law seq_count_where_mono<T>(xs: Seq<T>, p: ghost fn(T) -> bool, q: ghost fn(T) -> bool)
    requires forall x: T { p(x) ==> q(x) }
    ensures seq_count_where(xs, p) <= seq_count_where(xs, q)
    decreases xs.len()
{
    by then(induction(xs), crush([seq_count_where]))
}

/// Partitioning a sequence's count by an arbitrary boolean predicate `q`.
law seq_count_where_split<T>(xs: Seq<T>, p: ghost fn(T) -> bool, q: ghost fn(T) -> bool)
    ensures seq_count_where(xs, p)
        == seq_count_where(xs, |x| p(x) && q(x)) + seq_count_where(xs, |x| p(x) && !q(x))
    decreases xs.len()
{
    by then(induction(xs), crush([seq_count_where]))
}

/// Canonical finite ghost set over `T`.
///
/// Fields are private so the finite-support invariant holds at every module boundary.
/// Both `mem` and `count_where` are uniquely determined by membership, yielding exact
/// extensionality `Set::ext` under `{propext, Quot.sound}`.
pub ghost struct Set<T> {
    mem: ghost fn(T) -> bool,
    count_where: ghost fn(ghost fn(T) -> bool) -> Nat,
} invariant {
    exists xs: Seq<T> {
        seq_nodup(xs)
            && (forall x: T { (self.mem)(x) <==> seq_has(xs, x) })
            && (forall p: ghost fn(T) -> bool { (self.count_where)(p) == seq_count_where(xs, p) })
    }
}

impl<T> Copy for Set<T> {
    open(pub) fn copy(&self) -> (r: Set<T>)
        ensures r == *self
    {
        *self
    }
}

impl<T> Set<T> {
    /// The empty set containing no elements.
    pub open(pub) fn empty() -> (s: Set<T>)
        ensures s.card() == 0 && forall x: T { !s.contains(x) }
    {
        Set {
            mem: |_| false,
            count_where: |_| 0,
        }
    }

    /// Decidable membership test `x ∈ self`.
    pub open(pub) fn contains(self, x: T) -> bool {
        (self.mem)(x)
    }

    /// Exact finite cardinality `|self|`.
    pub open(pub) fn card(self) -> Nat {
        (self.count_where)(|_| true)
    }

    /// Whether `self` contains zero elements.
    pub open(pub) fn is_empty(self) -> (b: bool)
        ensures b <==> (self.card() == 0)
    {
        self.card() == 0
    }

    /// Set union `self ∪ other`.
    pub open(pub) fn union(self, other: Set<T>) -> (s: Set<T>)
        ensures forall x: T { s.contains(x) == (self.contains(x) || other.contains(x)) }
    {
        Set {
            mem: |y| (self.mem)(y) || (other.mem)(y),
            count_where: |p| (self.count_where)(p) + (other.count_where)(|y| !(self.mem)(y) && p(y)),
        }
    }

    /// Set intersection `self ∩ other`.
    pub open(pub) fn inter(self, other: Set<T>) -> (s: Set<T>)
        ensures forall x: T { s.contains(x) == (self.contains(x) && other.contains(x)) }
    {
        Set {
            mem: |y| (self.mem)(y) && (other.mem)(y),
            count_where: |p| (self.count_where)(|y| (other.mem)(y) && p(y)),
        }
    }

    /// Set difference `self \ other`.
    pub open(pub) fn diff(self, other: Set<T>) -> (s: Set<T>)
        ensures forall x: T { s.contains(x) == (self.contains(x) && !other.contains(x)) }
    {
        Set {
            mem: |y| (self.mem)(y) && !(other.mem)(y),
            count_where: |p| (self.count_where)(|y| !(other.mem)(y) && p(y)),
        }
    }

    /// Subsets `self` to the elements satisfying boolean predicate `pred`.
    pub open(pub) fn filter(self, pred: ghost fn(T) -> bool) -> (s: Set<T>)
        ensures forall x: T { s.contains(x) == (self.contains(x) && pred(x)) }
    {
        Set {
            mem: |y| (self.mem)(y) && pred(y),
            count_where: |p| (self.count_where)(|y| pred(y) && p(y)),
        }
    }

    /// Decidable subset test `self ⊆ other`, computed via `|self \ other| == 0`.
    pub open(pub) fn subset(self, other: Set<T>) -> (b: bool)
        ensures b <==> forall x: T { self.contains(x) ==> other.contains(x) }
    {
        self.diff(other).card() == 0
    }

    /// Decidable disjointness test `self ∩ other == ∅`.
    pub open(pub) fn is_disjoint(self, other: Set<T>) -> (b: bool)
        ensures b <==> forall x: T { !(self.contains(x) && other.contains(x)) }
    {
        self.inter(other).card() == 0
    }

    /// Set extensionality: sets with equal membership at every element are equal.
    #[ext]
    pub law ext(a: Set<T>, b: Set<T>)
        requires same: forall x: T { a.contains(x) == b.contains(x) }
        ensures a == b
    {
        assert mem_eq: a.mem == b.mem by {
            assert mem_pw: forall x: T { (a.mem)(x) == (b.mem)(x) } by crush([Set::contains, same]);
            by fun_ext(a.mem, b.mem)
        };
        assert cw_eq: a.count_where == b.count_where by {
            assert cw_pw: forall p: ghost fn(T) -> bool { (a.count_where)(p) == (b.count_where)(p) }
                by crush([nodup_same_elems_count_where, Set::contains, same]);
            by fun_ext(a.count_where, b.count_where)
        };
        by crush([mem_eq, cw_eq])
    }

    /// The empty set contains no element.
    #[simp]
    pub law contains_empty(x: T)
        ensures !Set::<T>::empty().contains(x)
        by simp([Set::empty, Set::contains]);

    /// The empty set has cardinality `0`.
    #[simp]
    pub law card_empty()
        ensures Set::<T>::empty().card() == 0
        by simp([Set::empty, Set::card]);

    /// `s.is_empty()` holds iff `s == Set::empty()`.
    #[simp]
    pub law is_empty_iff_eq_empty(s: Set<T>)
        ensures s.is_empty() <==> s == Set::empty()
        by crush([Set::is_empty, Set::empty, Set::card, Set::ext, nodup_count_where_zero_iff]);

    /// Membership in `a.union(b)`.
    #[simp]
    pub law contains_union(a: Set<T>, b: Set<T>, x: T)
        ensures a.union(b).contains(x) == (a.contains(x) || b.contains(x))
        by simp([Set::union, Set::contains]);

    /// Membership in `a.inter(b)`.
    #[simp]
    pub law contains_inter(a: Set<T>, b: Set<T>, x: T)
        ensures a.inter(b).contains(x) == (a.contains(x) && b.contains(x))
        by simp([Set::inter, Set::contains]);

    /// Membership in `a.diff(b)`.
    #[simp]
    pub law contains_diff(a: Set<T>, b: Set<T>, x: T)
        ensures a.diff(b).contains(x) == (a.contains(x) && !b.contains(x))
        by simp([Set::diff, Set::contains]);

    /// Membership in `a.filter(p)`.
    #[simp]
    pub law contains_filter(a: Set<T>, p: ghost fn(T) -> bool, x: T)
        ensures a.filter(p).contains(x) == (a.contains(x) && p(x))
        by simp([Set::filter, Set::contains]);

    /// Pointwise elimination of `a.subset(b)`.
    #[elim]
    pub law subset_elim(a: Set<T>, b: Set<T>, x: T)
        requires a.subset(b) && a.contains(x)
        ensures b.contains(x)
        by crush([Set::subset, Set::diff, Set::card, nodup_count_where_zero_iff]);

    /// Pointwise characterization of `a.subset(b)`.
    pub law subset_iff(a: Set<T>, b: Set<T>)
        ensures a.subset(b) <==> forall x: T { a.contains(x) ==> b.contains(x) }
        by crush([Set::subset, Set::diff, Set::card, nodup_count_where_zero_iff]);

    /// Reflexivity of `subset`.
    #[simp]
    pub law subset_refl(a: Set<T>)
        ensures a.subset(a)
        by crush([Set::subset_iff]);

    /// Empty set is a subset of every set.
    #[simp]
    pub law empty_subset(a: Set<T>)
        ensures Set::empty().subset(a)
        by crush([Set::subset_iff, Set::contains_empty]);

    /// Transitivity of `subset`.
    pub law subset_trans(a: Set<T>, b: Set<T>, c: Set<T>)
        requires a.subset(b) && b.subset(c)
        ensures a.subset(c)
        by crush([Set::subset_iff]);

    /// Antisymmetry of `subset`.
    pub law subset_antisym(a: Set<T>, b: Set<T>)
        requires a.subset(b) && b.subset(a)
        ensures a == b
        by crush([Set::subset_iff, Set::ext]);

    /// Commutativity of set union.
    pub law union_comm(a: Set<T>, b: Set<T>)
        ensures a.union(b) == b.union(a)
        by crush([Set::ext, Set::contains_union]);

    /// Associativity of set union.
    pub law union_assoc(a: Set<T>, b: Set<T>, c: Set<T>)
        ensures a.union(b).union(c) == a.union(b.union(c))
        by crush([Set::ext, Set::contains_union]);

    /// Right identity of set union.
    #[simp]
    pub law union_empty_r(a: Set<T>)
        ensures a.union(Set::empty()) == a
        by crush([Set::ext, Set::contains_union, Set::contains_empty]);

    /// Left identity of set union.
    #[simp]
    pub law union_empty_l(a: Set<T>)
        ensures Set::empty().union(a) == a
        by crush([Set::ext, Set::contains_union, Set::contains_empty]);

    /// Idempotence of set union.
    #[simp]
    pub law union_idem(a: Set<T>)
        ensures a.union(a) == a
        by crush([Set::ext, Set::contains_union]);

    /// Commutativity of set intersection.
    pub law inter_comm(a: Set<T>, b: Set<T>)
        ensures a.inter(b) == b.inter(a)
        by crush([Set::ext, Set::contains_inter]);

    /// Associativity of set intersection.
    pub law inter_assoc(a: Set<T>, b: Set<T>, c: Set<T>)
        ensures a.inter(b).inter(c) == a.inter(b.inter(c))
        by crush([Set::ext, Set::contains_inter]);

    /// Right annihilation of set intersection.
    #[simp]
    pub law inter_empty_r(a: Set<T>)
        ensures a.inter(Set::empty()) == Set::empty()
        by crush([Set::ext, Set::contains_inter, Set::contains_empty]);

    /// Left annihilation of set intersection.
    #[simp]
    pub law inter_empty_l(a: Set<T>)
        ensures Set::empty().inter(a) == Set::empty()
        by crush([Set::ext, Set::contains_inter, Set::contains_empty]);

    /// Idempotence of set intersection.
    #[simp]
    pub law inter_idem(a: Set<T>)
        ensures a.inter(a) == a
        by crush([Set::ext, Set::contains_inter]);

    /// Distributivity of union over intersection.
    pub law union_inter_distrib(a: Set<T>, b: Set<T>, c: Set<T>)
        ensures a.union(b.inter(c)) == a.union(b).inter(a.union(c))
        by crush([Set::ext, Set::contains_union, Set::contains_inter]);

    /// Distributivity of intersection over union.
    pub law inter_union_distrib(a: Set<T>, b: Set<T>, c: Set<T>)
        ensures a.inter(b.union(c)) == a.inter(b).union(a.inter(c))
        by crush([Set::ext, Set::contains_union, Set::contains_inter]);

    /// Right identity of set difference.
    #[simp]
    pub law diff_empty_r(a: Set<T>)
        ensures a.diff(Set::empty()) == a
        by crush([Set::ext, Set::contains_diff, Set::contains_empty]);

    /// Left annihilation of set difference.
    #[simp]
    pub law diff_empty_l(a: Set<T>)
        ensures Set::empty().diff(a) == Set::empty()
        by crush([Set::ext, Set::contains_diff, Set::contains_empty]);

    /// Self-difference is empty.
    #[simp]
    pub law diff_self(a: Set<T>)
        ensures a.diff(a) == Set::empty()
        by crush([Set::ext, Set::contains_diff, Set::contains_empty]);

    /// Partitioning `a` by `b`: `|a| == |a ∩ b| + |a \ b|`.
    pub law card_inter_add_diff(a: Set<T>, b: Set<T>)
        ensures a.card() == a.inter(b).card() + a.diff(b).card()
        by crush([Set::card, Set::inter, Set::diff, seq_count_where_split]);

    /// Inclusion-exclusion cardinality identity: `|a ∪ b| + |a ∩ b| == |a| + |b|`.
    pub law card_union_add_inter(a: Set<T>, b: Set<T>)
        ensures a.union(b).card() + a.inter(b).card() == a.card() + b.card()
        by crush([Set::card, Set::union, Set::inter, Set::card_inter_add_diff, Set::inter_comm]);

    /// Disjoint union adds cardinalities.
    pub law card_union_disjoint(a: Set<T>, b: Set<T>)
        requires a.is_disjoint(b)
        ensures a.union(b).card() == a.card() + b.card()
        by crush([Set::is_disjoint, Set::card_union_add_inter]);

    /// Subset monotonicity of cardinality: `a ⊆ b ==> |a| <= |b|`.
    pub law card_subset_le(a: Set<T>, b: Set<T>)
        requires a.subset(b)
        ensures a.card() <= b.card()
        by crush([Set::subset, Set::card_inter_add_diff, Set::inter_comm, seq_count_where_mono]);
}

impl<T: Eq> Set<T> {
    /// Singleton set `{x}`.
    pub open(pub) fn singleton(x: T) -> (s: Set<T>)
        ensures s.card() == 1 && forall y: T { s.contains(y) == (y == x) }
    {
        Set {
            mem: |y| y == x,
            count_where: |p| if p(x) { 1 } else { 0 },
        }
    }

    /// Pure insertion `self ∪ {x}`.
    pub open(pub) fn insert(self, x: T) -> (s: Set<T>)
        ensures forall y: T { s.contains(y) == (y == x || self.contains(y)) }
        ensures s.card() == (if self.contains(x) { self.card() } else { self.card() + 1 })
    {
        Set {
            mem: |y| y == x || (self.mem)(y),
            count_where: |p| (self.count_where)(p) + (if !(self.mem)(x) && p(x) { 1 } else { 0 }),
        }
    }

    /// Pure removal `self \ {x}`.
    pub open(pub) fn remove(self, x: T) -> (s: Set<T>)
        ensures forall y: T { s.contains(y) == (y != x && self.contains(y)) }
        ensures s.card() == (if self.contains(x) { self.card().saturating_sub(1) } else { self.card() })
    {
        Set {
            mem: |y| y != x && (self.mem)(y),
            count_where: |p| {
                (self.count_where)(p).saturating_sub(if (self.mem)(x) && p(x) { 1 } else { 0 })
            },
        }
    }

    /// Set of distinct elements occurring in sequence `xs`.
    pub open(pub) fn from_seq(xs: Seq<T>) -> (s: Set<T>)
        ensures forall x: T { s.contains(x) == xs.contains(x) }
        decreases xs.len()
    {
        if xs.len() == 0 {
            Set::empty()
        } else {
            Set::from_seq(xs.subrange(1, xs.len())).insert(xs.index_at(0))
        }
    }

    /// Builds a `Set<T>` from a fixed array literal `[x0, ..]`.
    pub open(pub) fn from<const N: usize>(xs: [T; N]) -> (s: Set<T>)
        ensures forall x: T { s.contains(x) == Seq::from::<N>(xs).contains(x) }
    {
        Set::from_seq(Seq::from::<N>(xs))
    }

    /// Membership in a singleton set `{x}`.
    #[simp]
    pub law contains_singleton(x: T, y: T)
        ensures Set::singleton(x).contains(y) == (y == x)
        by simp([Set::singleton, Set::contains]);

    /// Cardinality of a singleton set is `1`.
    #[simp]
    pub law card_singleton(x: T)
        ensures Set::singleton(x).card() == 1
        by simp([Set::singleton, Set::card]);

    /// Membership after `insert`.
    #[simp]
    pub law contains_insert(s: Set<T>, x: T, y: T)
        ensures s.insert(x).contains(y) == (y == x || s.contains(y))
        by simp([Set::insert, Set::contains]);

    /// Membership after `insert` at the inserted element.
    #[simp]
    pub law contains_insert_same(s: Set<T>, x: T)
        ensures s.insert(x).contains(x)
        by simp([Set::contains_insert]);

    /// Membership after `remove`.
    #[simp]
    pub law contains_remove(s: Set<T>, x: T, y: T)
        ensures s.remove(x).contains(y) == (y != x && s.contains(y))
        by simp([Set::remove, Set::contains]);

    /// Membership after `remove` at the removed element is `false`.
    #[simp]
    pub law contains_remove_same(s: Set<T>, x: T)
        ensures !s.remove(x).contains(x)
        by simp([Set::contains_remove]);

    /// Cardinality after `insert`.
    #[simp]
    pub law card_insert(s: Set<T>, x: T)
        ensures s.insert(x).card() == (if s.contains(x) { s.card() } else { s.card() + 1 })
        by simp([Set::insert, Set::card, Set::contains]);

    /// Cardinality after `remove`.
    #[simp]
    pub law card_remove(s: Set<T>, x: T)
        ensures s.remove(x).card() == (if s.contains(x) { s.card().saturating_sub(1) } else { s.card() })
        by simp([Set::remove, Set::card, Set::contains]);

    /// Inserting an already-present element leaves `s` unchanged.
    #[simp]
    pub law insert_present(s: Set<T>, x: T)
        requires s.contains(x)
        ensures s.insert(x) == s
        by crush([Set::ext, Set::contains_insert]);

    /// Removing an absent element leaves `s` unchanged.
    #[simp]
    pub law remove_absent(s: Set<T>, x: T)
        requires !s.contains(x)
        ensures s.remove(x) == s
        by crush([Set::ext, Set::contains_remove]);

    /// Double insertion of the same element is idempotent.
    #[simp]
    pub law insert_idem(s: Set<T>, x: T)
        ensures s.insert(x).insert(x) == s.insert(x)
        by crush([Set::ext, Set::contains_insert]);

    /// Inserting two elements commutes.
    pub law insert_comm(s: Set<T>, x: T, y: T)
        ensures s.insert(x).insert(y) == s.insert(y).insert(x)
        by crush([Set::ext, Set::contains_insert]);

    /// `s.insert(x) == s.union(Set::singleton(x))`.
    pub law insert_eq_union_singleton(s: Set<T>, x: T)
        ensures s.insert(x) == s.union(Set::singleton(x))
        by crush([Set::ext, Set::contains_insert, Set::contains_union, Set::contains_singleton]);

    /// `s.remove(x) == s.diff(Set::singleton(x))`.
    pub law remove_eq_diff_singleton(s: Set<T>, x: T)
        ensures s.remove(x) == s.diff(Set::singleton(x))
        by crush([Set::ext, Set::contains_remove, Set::contains_diff, Set::contains_singleton]);

    /// Inserting then removing `x` equals removing `x`.
    #[simp]
    pub law remove_insert_same(s: Set<T>, x: T)
        ensures s.insert(x).remove(x) == s.remove(x)
        by crush([Set::ext, Set::contains_insert, Set::contains_remove]);

    /// Inserting `x` and removing distinct `y` commute.
    pub law remove_insert_other(s: Set<T>, x: T, y: T)
        requires x != y
        ensures s.insert(x).remove(y) == s.remove(y).insert(x)
        by crush([Set::ext, Set::contains_insert, Set::contains_remove]);

    /// Membership in `Set::from_seq(xs)` matches `xs.contains(x)`.
    #[simp]
    pub law contains_from_seq(xs: Seq<T>, x: T)
        ensures Set::from_seq(xs).contains(x) == xs.contains(x)
        by then(induction(xs), crush([Set::from_seq, Set::contains_insert, Set::contains_empty, Seq::contains]));
}
