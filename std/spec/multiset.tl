//! Mathematical ghost multiset (bag) `Multiset<T>` (`std/spec/multiset.tl`).
//!
//! Pure multiplicity-function bag `counts: ghost fn(T) -> Nat` with total `count`, `of_seq`,
//! `add`, `sub`, `insert`, `remove`, and extensionality `Multiset::ext` (`#[ext]`) proved purely
//! from `fun_ext` (`Quot.sound` only, zero `Classical.choice`).

use crate::spec::set::fun_ext;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::seq::Seq;
use tactics_api::attrs::{elim, ext, simp};

/// Mathematical ghost multiset (bag) mapping each element `x: T` to its multiplicity `Nat`.
pub ghost struct Multiset<T> {
    counts: ghost fn(T) -> Nat,
}

impl<T> Copy for Multiset<T> {
    open(pub) fn copy(&self) -> (r: Multiset<T>)
        ensures r == *self
    {
        *self
    }
}

impl<T> Multiset<T> {
    /// Empty multiset with multiplicity `0` for every element.
    pub open(pub) fn empty() -> (m: Multiset<T>)
        ensures forall x: T { m.count(x) == 0 }
    {
        Multiset { counts: |_| 0 }
    }

    /// Multiplicity of `x` in `self`.
    pub open(pub) fn count(self, x: T) -> Nat {
        (self.counts)(x)
    }

    /// Decidable test whether `x` appears at least once in `self`.
    pub open(pub) fn contains(self, x: T) -> (b: bool)
        ensures b == (self.count(x) > 0)
    {
        (self.counts)(x) > 0
    }

    /// Multiset sum adding multiplicities pointwise.
    pub open(pub) fn add(self, other: Multiset<T>) -> (m: Multiset<T>)
        ensures forall x: T { m.count(x) == self.count(x) + other.count(x) }
    {
        Multiset { counts: |x| (self.counts)(x) + (other.counts)(x) }
    }

    /// Truncating multiset difference subtracting multiplicities pointwise via `Nat::saturating_sub`.
    pub open(pub) fn sub(self, other: Multiset<T>) -> (m: Multiset<T>)
        ensures forall x: T { m.count(x) == self.count(x).saturating_sub(other.count(x)) }
    {
        Multiset { counts: |x| (self.counts)(x).saturating_sub((other.counts)(x)) }
    }

    /// Keeps only elements satisfying boolean predicate `pred`, zeroing all other multiplicities.
    pub open(pub) fn filter(self, pred: ghost fn(T) -> bool) -> (m: Multiset<T>)
        ensures forall x: T { m.count(x) == (if pred(x) { self.count(x) } else { 0 }) }
    {
        Multiset { counts: |x| if pred(x) { (self.counts)(x) } else { 0 } }
    }

    /// Pointwise sub-multiset order `self ⊆ other`.
    pub open(pub) fn subbag(self, other: Multiset<T>) -> Prop {
        forall x: T { self.count(x) <= other.count(x) }
    }

    /// Multiset extensionality: multisets with equal multiplicities at every element are equal.
    #[ext]
    pub law ext(a: Multiset<T>, b: Multiset<T>)
        requires same: forall x: T { a.count(x) == b.count(x) }
        ensures a == b
    {
        assert fn_eq: a.counts == b.counts by {
            assert pw: forall x: T { (a.counts)(x) == (b.counts)(x) } by crush([Multiset::count, same]);
            by fun_ext(a.counts, b.counts)
        };
        by crush([fn_eq])
    }

    /// Every element has count `0` in `Multiset::empty()`.
    #[simp]
    pub law count_empty(x: T)
        ensures Multiset::<T>::empty().count(x) == 0
        by simp([Multiset::empty, Multiset::count]);

    /// `contains(x)` is equivalent to `count(x) > 0`.
    #[simp]
    pub law contains_def(m: Multiset<T>, x: T)
        ensures m.contains(x) == (m.count(x) > 0)
        by simp([Multiset::contains, Multiset::count]);

    /// Multiplicity in `a.add(b)`.
    #[simp]
    pub law count_add(a: Multiset<T>, b: Multiset<T>, x: T)
        ensures a.add(b).count(x) == a.count(x) + b.count(x)
        by simp([Multiset::add, Multiset::count]);

    /// Multiplicity in `a.sub(b)`.
    #[simp]
    pub law count_sub(a: Multiset<T>, b: Multiset<T>, x: T)
        ensures a.sub(b).count(x) == a.count(x).saturating_sub(b.count(x))
        by simp([Multiset::sub, Multiset::count]);

    /// Multiplicity in `a.filter(p)`.
    #[simp]
    pub law count_filter(a: Multiset<T>, p: ghost fn(T) -> bool, x: T)
        ensures a.filter(p).count(x) == (if p(x) { a.count(x) } else { 0 })
        by simp([Multiset::filter, Multiset::count]);

    /// Right identity of multiset addition.
    #[simp]
    pub law add_empty_r(a: Multiset<T>)
        ensures a.add(Multiset::empty()) == a
        by crush([Multiset::ext, Multiset::count_add, Multiset::count_empty]);

    /// Left identity of multiset addition.
    #[simp]
    pub law add_empty_l(a: Multiset<T>)
        ensures Multiset::empty().add(a) == a
        by crush([Multiset::ext, Multiset::count_add, Multiset::count_empty]);

    /// Commutativity of multiset addition.
    pub law add_comm(a: Multiset<T>, b: Multiset<T>)
        ensures a.add(b) == b.add(a)
        by crush([Multiset::ext, Multiset::count_add]);

    /// Associativity of multiset addition.
    pub law add_assoc(a: Multiset<T>, b: Multiset<T>, c: Multiset<T>)
        ensures a.add(b).add(c) == a.add(b.add(c))
        by crush([Multiset::ext, Multiset::count_add]);

    /// Subtracting the empty multiset leaves `a` unchanged.
    #[simp]
    pub law sub_empty_r(a: Multiset<T>)
        ensures a.sub(Multiset::empty()) == a
        by crush([Multiset::ext, Multiset::count_sub, Multiset::count_empty]);

    /// Subtracting from the empty multiset yields the empty multiset.
    #[simp]
    pub law sub_empty_l(a: Multiset<T>)
        ensures Multiset::empty().sub(a) == Multiset::empty()
        by crush([Multiset::ext, Multiset::count_sub, Multiset::count_empty]);

    /// Subtracting a multiset from itself yields the empty multiset.
    #[simp]
    pub law sub_self(a: Multiset<T>)
        ensures a.sub(a) == Multiset::empty()
        by crush([Multiset::ext, Multiset::count_sub, Multiset::count_empty]);

    /// Right cancellation `(a + b) - b == a`.
    #[simp]
    pub law add_sub_cancel_r(a: Multiset<T>, b: Multiset<T>)
        ensures a.add(b).sub(b) == a
        by crush([Multiset::ext, Multiset::count_add, Multiset::count_sub]);

    /// Left cancellation `(a + b) - a == b`.
    #[simp]
    pub law add_sub_cancel_l(a: Multiset<T>, b: Multiset<T>)
        ensures a.add(b).sub(a) == b
        by crush([Multiset::ext, Multiset::count_add, Multiset::count_sub]);

    /// Subtraction followed by addition recovers `a` when `b` is a sub-multiset of `a`.
    pub law sub_add_cancel(a: Multiset<T>, b: Multiset<T>)
        requires b.subbag(a)
        ensures a.sub(b).add(b) == a
        by crush([Multiset::ext, Multiset::subbag, Multiset::count_add, Multiset::count_sub]);

    /// Pointwise elimination of `a.subbag(b)`.
    #[elim]
    pub law subbag_elim(a: Multiset<T>, b: Multiset<T>, x: T)
        requires a.subbag(b)
        ensures a.count(x) <= b.count(x)
        by crush([Multiset::subbag]);

    /// Reflexivity of `subbag`.
    #[simp]
    pub law subbag_refl(a: Multiset<T>)
        ensures a.subbag(a)
        by crush([Multiset::subbag]);

    /// Antisymmetry of `subbag`.
    pub law subbag_antisym(a: Multiset<T>, b: Multiset<T>)
        requires a.subbag(b) && b.subbag(a)
        ensures a == b
        by crush([Multiset::ext, Multiset::subbag]);

    /// Transitivity of `subbag`.
    pub law subbag_trans(a: Multiset<T>, b: Multiset<T>, c: Multiset<T>)
        requires a.subbag(b) && b.subbag(c)
        ensures a.subbag(c)
        by crush([Multiset::subbag]);
}

/// Counting occurrences across concatenation splits additively.
law seq_count_append<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    ensures (a ++ b).count(x) == a.count(x) + b.count(x)
    decreases a.len()
{
    if a.len() == 0 {
        by simp([Seq::empty_append, Seq::count])
    } else {
        seq_count_append(a.subrange(1, a.len()), b, x);
        by crush([Seq::count])
    }
}

/// Replacing element `i` shifts only the old and new elements' counts.
law seq_count_set<T: Eq>(s: Seq<T>, i: Nat, y: T, x: T)
    requires i < s.len()
    ensures s.set(i, y).count(x) + (if s.index_at(i) == x { 1 } else { 0 })
        == s.count(x) + (if y == x { 1 } else { 0 })
    decreases s.len()
{
    if i == 0 {
        by crush([Seq::count])
    } else {
        seq_count_set(s.subrange(1, s.len()), i - 1, y, x);
        by crush([Seq::count])
    }
}

impl<T: Eq> Multiset<T> {
    /// Singleton multiset `{|x|}` containing one copy of `x`.
    pub open(pub) fn singleton(x: T) -> (m: Multiset<T>)
        ensures forall y: T { m.count(y) == (if y == x { 1 } else { 0 }) }
    {
        Multiset { counts: |y| if y == x { 1 } else { 0 } }
    }

    /// Inserts one copy of `x`, incrementing `count(x)` by `1`.
    pub open(pub) fn insert(self, x: T) -> (m: Multiset<T>)
        ensures forall y: T { m.count(y) == (if y == x { self.count(y) + 1 } else { self.count(y) }) }
    {
        Multiset { counts: |y| if y == x { (self.counts)(y) + 1 } else { (self.counts)(y) } }
    }

    /// Removes at most one copy of `x`, decrementing `count(x)` with saturation at `0`.
    pub open(pub) fn remove(self, x: T) -> (m: Multiset<T>)
        ensures forall y: T {
            m.count(y) == (if y == x { self.count(y).saturating_sub(1) } else { self.count(y) })
        }
    {
        Multiset {
            counts: |y| if y == x { (self.counts)(y).saturating_sub(1) } else { (self.counts)(y) },
        }
    }

    /// Converts a finite sequence `s: Seq<T>` into its element-multiplicity multiset.
    pub open(pub) fn of_seq(s: Seq<T>) -> (m: Multiset<T>)
        ensures forall x: T { m.count(x) == s.count(x) }
    {
        Multiset { counts: |x| s.count(x) }
    }

    /// Multiplicity in `Multiset::singleton(x)`.
    #[simp]
    pub law count_singleton(x: T, y: T)
        ensures Multiset::singleton(x).count(y) == (if y == x { 1 } else { 0 })
        by simp([Multiset::singleton, Multiset::count]);

    /// Multiplicity after `insert`.
    #[simp]
    pub law count_insert(m: Multiset<T>, x: T, y: T)
        ensures m.insert(x).count(y) == (if y == x { m.count(y) + 1 } else { m.count(y) })
        by simp([Multiset::insert, Multiset::count]);

    /// Multiplicity after `remove`.
    #[simp]
    pub law count_remove(m: Multiset<T>, x: T, y: T)
        ensures m.remove(x).count(y) == (if y == x { m.count(y).saturating_sub(1) } else { m.count(y) })
        by simp([Multiset::remove, Multiset::count]);

    /// Multiplicity in `Multiset::of_seq(s)` equals `s.count(x)`.
    #[simp]
    pub law count_of_seq(s: Seq<T>, x: T)
        ensures Multiset::of_seq(s).count(x) == s.count(x)
        by simp([Multiset::of_seq, Multiset::count]);

    /// `m.insert(x) == m.add(Multiset::singleton(x))`.
    pub law insert_eq_add_singleton(m: Multiset<T>, x: T)
        ensures m.insert(x) == m.add(Multiset::singleton(x))
        by crush([Multiset::ext, Multiset::count_insert, Multiset::count_add, Multiset::count_singleton]);

    /// Removing `x` immediately after inserting `x` recovers `m`.
    #[simp]
    pub law remove_insert_same(m: Multiset<T>, x: T)
        ensures m.insert(x).remove(x) == m
        by crush([Multiset::ext, Multiset::count_insert, Multiset::count_remove]);

    /// `Multiset::of_seq(Seq::empty()) == Multiset::empty()`.
    #[simp]
    pub law of_seq_empty()
        ensures Multiset::<T>::of_seq(Seq::empty()) == Multiset::empty()
        by crush([Multiset::ext, Multiset::count_of_seq, Multiset::count_empty, Seq::count]);

    /// `Multiset::of_seq(Seq::singleton(x)) == Multiset::singleton(x)`.
    #[simp]
    pub law of_seq_singleton(x: T)
        ensures Multiset::of_seq(Seq::singleton(x)) == Multiset::singleton(x)
        by crush([Multiset::ext, Multiset::count_of_seq, Multiset::count_singleton, Seq::singleton, Seq::count]);

    /// `Multiset::of_seq(Seq::cons(x, rest)) == Multiset::of_seq(rest).insert(x)`.
    #[simp]
    pub law of_seq_cons(x: T, rest: Seq<T>)
        ensures Multiset::of_seq(Seq::cons(x, rest)) == Multiset::of_seq(rest).insert(x)
        by crush([Multiset::ext, Multiset::count_of_seq, Multiset::count_insert, Seq::count]);

    /// `Multiset::of_seq(a ++ b) == Multiset::of_seq(a).add(Multiset::of_seq(b))`.
    #[simp]
    pub law of_seq_append(a: Seq<T>, b: Seq<T>)
        ensures Multiset::of_seq(a ++ b) == Multiset::of_seq(a).add(Multiset::of_seq(b))
        by crush([Multiset::ext, Multiset::count_of_seq, Multiset::count_add, seq_count_append]);

    /// `Multiset::of_seq(s.push(x)) == Multiset::of_seq(s).insert(x)`.
    #[simp]
    pub law of_seq_push(s: Seq<T>, x: T)
        ensures Multiset::of_seq(s.push(x)) == Multiset::of_seq(s).insert(x)
        by crush([Seq::push_eq_append, Multiset::of_seq_append, Multiset::of_seq_cons, Multiset::of_seq_empty, Multiset::add_empty_l, Multiset::add_empty_r, Multiset::insert_eq_add_singleton]);

    /// Updating slot `i` swaps one copy of `s[i]` for one copy of `y` in the multiset.
    pub law of_seq_set(s: Seq<T>, i: Nat, y: T)
        requires i < s.len()
        ensures Multiset::of_seq(s.set(i, y)).insert(s.index_at(i)) == Multiset::of_seq(s).insert(y)
        by crush([Multiset::ext, Multiset::count_of_seq, Multiset::count_insert, seq_count_set]);

    /// Exchanging two in-range elements preserves `Multiset::of_seq`.
    #[simp]
    pub law of_seq_swap(s: Seq<T>, i: Nat, j: Nat)
        requires i < s.len() && j < s.len()
        ensures Multiset::of_seq(s.swap(i, j)) == Multiset::of_seq(s)
    {
        let s1 = s.set(i, s.index_at(j));
        assert step1: Multiset::of_seq(s1).insert(s.index_at(i)) == Multiset::of_seq(s).insert(s.index_at(j))
            by Multiset::of_seq_set(s, i, s.index_at(j));
        assert step2: Multiset::of_seq(s1.set(j, s.index_at(i))).insert(s1.index_at(j))
            == Multiset::of_seq(s1).insert(s.index_at(i))
            by Multiset::of_seq_set(s1, j, s.index_at(i));
        by crush([Seq::swap, Multiset::ext, Multiset::count_insert, step1, step2])
    }
}
