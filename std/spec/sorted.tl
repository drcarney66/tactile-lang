//! Sequence sortedness, partition, binary-search monotonicity, and sort-specification laws (`std/spec/sorted.tl`).
//!
//! Defines `sorted_by`, `is_sorted`, `is_strictly_sorted`, `is_sorted_adj`, `is_partitioned`,
//! `is_partitioned_at`, and `is_sort_of` (`is_sorted(r) && is_perm(r, s)`), with full subslice,
//! partition, binary-search monotonicity, and sort-uniqueness laws.

use crate::spec::perm::{is_perm, perm_contains, perm_count, perm_len, perm_refl, perm_symm, perm_trans};
use lang::cmp::{Ord, le_antisym, le_lt_trans, le_refl, le_trans, lt_irrefl, lt_le_trans};
use lang::ghost_num::Nat;
use lang::seq::Seq;
use tactics_api::attrs::{elim, simp};

/// Pairwise sortedness of `s` under an arbitrary binary boolean comparator `le`.
pub open(pub) ghost fn sorted_by<T>(s: Seq<T>, le: ghost fn(T, T) -> bool) -> bool {
    forall i in 0..s.len(), j in (i + 1)..s.len() { le(s.index_at(i), s.index_at(j)) }
}

/// Non-decreasing pairwise sortedness of `s: Seq<T>` under `T: Ord`.
pub open(pub) ghost fn is_sorted<T: Ord>(s: Seq<T>) -> bool {
    sorted_by(s, |a, b| a <= b)
}

/// Strictly increasing pairwise sortedness of `s: Seq<T>` under `T: Ord`.
pub open(pub) ghost fn is_strictly_sorted<T: Ord>(s: Seq<T>) -> bool {
    sorted_by(s, |a, b| a < b)
}

/// Adjacent non-decreasing sortedness (`forall i in 1..s.len() { s[i - 1] <= s[i] }`).
pub open(pub) ghost fn is_sorted_adj<T: Ord>(s: Seq<T>) -> bool {
    forall i in 1..s.len() { s.index_at(i - 1) <= s.index_at(i) }
}

/// Every element of `lo` is `<=` every element of `hi`.
pub open(pub) ghost fn is_partitioned<T: Ord>(lo: Seq<T>, hi: Seq<T>) -> bool {
    forall i in 0..lo.len(), j in 0..hi.len() { lo.index_at(i) <= hi.index_at(j) }
}

/// `s` is partitioned at `split <= s.len()` around `pivot`: prefix `<= pivot` and suffix `>= pivot`.
pub open(pub) ghost fn is_partitioned_at<T: Ord>(s: Seq<T>, pivot: T, split: Nat) -> bool
    requires split <= s.len()
{
    (forall i in 0..split { s.index_at(i) <= pivot })
        && (forall j in split..s.len() { pivot <= s.index_at(j) })
}

/// Complete specification of sorting `s` into `r`: `r` is sorted and a permutation of `s`.
pub open(pub) ghost fn is_sort_of<T: Ord>(r: Seq<T>, s: Seq<T>) -> bool {
    is_sorted(r) && is_perm(r, s)
}

/// The empty sequence is sorted under any comparator.
#[simp]
pub law sorted_by_empty<T>(le: ghost fn(T, T) -> bool)
    ensures sorted_by(Seq::<T>::empty(), le)
    by crush([sorted_by, Seq::empty]);

/// Every singleton sequence is sorted under any comparator.
#[simp]
pub law sorted_by_singleton<T>(x: T, le: ghost fn(T, T) -> bool)
    ensures sorted_by(Seq::singleton(x), le)
    by crush([sorted_by, Seq::singleton]);

/// The empty sequence is sorted under `T: Ord`.
#[simp]
pub law is_sorted_empty<T: Ord>()
    ensures is_sorted(Seq::<T>::empty())
    by simp([is_sorted, sorted_by_empty]);

/// Every singleton sequence is sorted under `T: Ord`.
#[simp]
pub law is_sorted_singleton<T: Ord>(x: T)
    ensures is_sorted(Seq::singleton(x))
    by simp([is_sorted, sorted_by_singleton]);

/// Pointwise elimination of `sorted_by` at any ordered pair of indices `i < j < s.len()`.
#[elim]
pub law sorted_by_at<T>(s: Seq<T>, le: ghost fn(T, T) -> bool, i: Nat, j: Nat)
    requires ord: sorted_by(s, le)
    requires i < j && j < s.len()
    ensures le(s.index_at(i), s.index_at(j))
    by crush([ord, sorted_by]);

/// Pointwise elimination of `is_sorted` at any ordered pair `i < j < s.len()`.
#[elim]
pub law is_sorted_at<T: Ord>(s: Seq<T>, i: Nat, j: Nat)
    requires ord: is_sorted(s)
    requires i < j && j < s.len()
    ensures s.index_at(i) <= s.index_at(j)
    by crush([ord, is_sorted, sorted_by]);

/// Monotonicity of indexing into a sorted sequence (`i <= j < s.len() ==> s[i] <= s[j]`).
pub law is_sorted_le<T: Ord>(s: Seq<T>, i: Nat, j: Nat)
    requires is_sorted(s) && i <= j && j < s.len()
    ensures s.index_at(i) <= s.index_at(j)
{
    if i == j {
        by le_refl(s.index_at(i))
    } else {
        by is_sorted_at(s, i, j)
    }
}

/// Adjacent sortedness implies pairwise sortedness via transitivity of `<=`.
law sorted_adj_pair<T: Ord>(s: Seq<T>, i: Nat, j: Nat)
    requires is_sorted_adj(s) && i < j && j < s.len()
    ensures s.index_at(i) <= s.index_at(j)
    decreases j - i
{
    if j == i + 1 {
        by crush([is_sorted_adj])
    } else {
        sorted_adj_pair(s, i, j - 1);
        assert step: s.index_at(j - 1) <= s.index_at(j) by crush([is_sorted_adj]);
        by le_trans(s.index_at(i), s.index_at(j - 1), s.index_at(j))
    }
}

/// Pairwise `is_sorted(s)` is equivalent to adjacent `is_sorted_adj(s)`.
pub law is_sorted_iff_adj<T: Ord>(s: Seq<T>)
    ensures is_sorted(s) <==> is_sorted_adj(s)
{
    assert fwd: is_sorted(s) ==> is_sorted_adj(s) by crush([is_sorted, sorted_by, is_sorted_adj]);
    assert bwd: is_sorted_adj(s) ==> is_sorted(s) by {
        assert pairs: forall i in 0..s.len(), j in (i + 1)..s.len() { s.index_at(i) <= s.index_at(j) } by {
            by sorted_adj_pair(s, i, j)
        };
        by crush([is_sorted, sorted_by, pairs])
    };
    by crush([fwd, bwd])
}

/// Any contiguous subslice of a `sorted_by` sequence remains `sorted_by`.
pub law sorted_by_subrange<T>(s: Seq<T>, le: ghost fn(T, T) -> bool, lo: Nat, hi: Nat)
    requires sorted_by(s, le) && lo <= hi && hi <= s.len()
    ensures sorted_by(s.subrange(lo, hi), le)
    by crush([sorted_by, Seq::subrange]);

/// Any contiguous subslice of a sorted sequence remains sorted.
pub law is_sorted_subrange<T: Ord>(s: Seq<T>, lo: Nat, hi: Nat)
    requires is_sorted(s) && lo <= hi && hi <= s.len()
    ensures is_sorted(s.subrange(lo, hi))
    by crush([is_sorted, sorted_by_subrange]);

/// Any prefix `s[..n]` of a sorted sequence is sorted.
pub law is_sorted_prefix<T: Ord>(s: Seq<T>, n: Nat)
    requires is_sorted(s) && n <= s.len()
    ensures is_sorted(s.subrange(0, n))
    by is_sorted_subrange(s, 0, n);

/// Any suffix `s[n..]` of a sorted sequence is sorted.
pub law is_sorted_suffix<T: Ord>(s: Seq<T>, n: Nat)
    requires is_sorted(s) && n <= s.len()
    ensures is_sorted(s.subrange(n, s.len()))
    by is_sorted_subrange(s, n, s.len());

/// Pushing an element `>=` all existing elements preserves `is_sorted`.
pub law is_sorted_push<T: Ord>(s: Seq<T>, x: T)
    requires is_sorted(s)
    requires s.len() == 0 || s.index_at(s.len() - 1) <= x
    ensures is_sorted(s.push(x))
{
    assert adj: is_sorted_adj(s.push(x)) by crush([is_sorted_iff_adj, is_sorted_adj, Seq::push]);
    by crush([is_sorted_iff_adj, adj])
}

/// Prepending an element `<=` the head preserves `is_sorted`.
pub law is_sorted_cons<T: Ord>(x: T, s: Seq<T>)
    requires is_sorted(s)
    requires s.len() == 0 || x <= s.index_at(0)
    ensures is_sorted(Seq::cons(x, s))
{
    assert adj: is_sorted_adj(Seq::cons(x, s)) by crush([is_sorted_iff_adj, is_sorted_adj, Seq::cons]);
    by crush([is_sorted_iff_adj, adj])
}

/// Concatenation `a ++ b` is sorted iff `a` and `b` are sorted and `is_partitioned(a, b)`.
pub law is_sorted_append_iff<T: Ord>(a: Seq<T>, b: Seq<T>)
    ensures is_sorted(a ++ b) <==> (is_sorted(a) && is_sorted(b) && is_partitioned(a, b))
    by crush([is_sorted, sorted_by, is_partitioned, Seq::len_append]);

/// Joining two sorted, mutually partitioned halves yields a sorted sequence.
pub law is_sorted_partition_two<T: Ord>(a: Seq<T>, b: Seq<T>)
    requires is_sorted(a) && is_sorted(b) && is_partitioned(a, b)
    ensures is_sorted(a ++ b)
    by crush([is_sorted_append_iff]);

/// Quicksort partition join: two sorted halves separated by `pivot` yield a sorted sequence.
pub law is_sorted_partition_join<T: Ord>(a: Seq<T>, pivot: T, b: Seq<T>)
    requires is_sorted(a) && is_sorted(b)
    requires forall i in 0..a.len() { a.index_at(i) <= pivot }
    requires forall j in 0..b.len() { pivot <= b.index_at(j) }
    ensures is_sorted(a.push(pivot) ++ b)
{
    assert left_sorted: is_sorted(a.push(pivot)) by is_sorted_push(a, pivot);
    assert part: is_partitioned(a.push(pivot), b) by {
        assert all: forall i in 0..a.push(pivot).len(), j in 0..b.len() {
            a.push(pivot).index_at(i) <= b.index_at(j)
        } by {
            if i < a.len() {
                le_trans(a.index_at(i), pivot, b.index_at(j));
                by crush([Seq::push])
            } else {
                by crush([Seq::push])
            }
        };
        by crush([is_partitioned, all])
    };
    by is_sorted_partition_two(a.push(pivot), b)
}

/// Partitioning `s` at `split` around `pivot` makes the prefix and suffix mutually partitioned.
pub law is_partitioned_of_partitioned_at<T: Ord>(s: Seq<T>, pivot: T, split: Nat)
    requires split <= s.len() && is_partitioned_at(s, pivot, split)
    ensures is_partitioned(s.subrange(0, split), s.subrange(split, s.len()))
{
    assert all: forall i in 0..split, j in 0..(s.len() - split) {
        s.subrange(0, split).index_at(i) <= s.subrange(split, s.len()).index_at(j)
    } by {
        le_trans(s.index_at(i), pivot, s.index_at(split + j));
        by crush([is_partitioned_at, Seq::subrange])
    };
    by crush([is_partitioned, Seq::subrange, all])
}

/// Binary-search left monotonicity: if `s[mid] < key`, every element in `0..=mid` is `< key`.
pub law bsearch_left_below<T: Ord>(s: Seq<T>, mid: Nat, key: T)
    requires is_sorted(s) && mid < s.len() && s.index_at(mid) < key
    ensures forall j in 0..(mid + 1) { s.index_at(j) < key }
{
    assert all: forall j in 0..(mid + 1) { s.index_at(j) < key } by {
        is_sorted_le(s, j, mid);
        by le_lt_trans(s.index_at(j), s.index_at(mid), key)
    };
    by all
}

/// Binary-search right monotonicity: if `key < s[mid]`, every element in `mid..s.len()` is `> key`.
pub law bsearch_right_above<T: Ord>(s: Seq<T>, mid: Nat, key: T)
    requires is_sorted(s) && mid < s.len() && key < s.index_at(mid)
    ensures forall j in mid..s.len() { key < s.index_at(j) }
{
    assert all: forall j in mid..s.len() { key < s.index_at(j) } by {
        is_sorted_le(s, mid, j);
        by lt_le_trans(key, s.index_at(mid), s.index_at(j))
    };
    by all
}

/// Binary-search absence certificate: strict `< key` below `pos` and `> key` from `pos` rules out `key`.
pub law bsearch_not_found<T: Ord>(s: Seq<T>, pos: Nat, key: T)
    requires is_sorted(s) && pos <= s.len()
    requires forall j in 0..pos { s.index_at(j) < key }
    requires forall j in pos..s.len() { key < s.index_at(j) }
    ensures forall j in 0..s.len() { s.index_at(j) != key }
    by crush([T::cmp_eq, lt_irrefl]);

/// Lower-bound uniqueness: if all elements before `pos` are `< key` and `s[pos] == key`,
/// then `pos` is the earliest occurrence of `key` in `s`.
pub law bsearch_first_ge<T: Ord>(s: Seq<T>, pos: Nat, key: T)
    requires is_sorted(s) && pos < s.len() && s.index_at(pos) == key
    requires forall j in 0..pos { s.index_at(j) < key }
    ensures forall j in 0..s.len() { s.index_at(j) == key ==> pos <= j }
    by crush([T::cmp_eq, lt_irrefl]);

/// Strictly sorted sequences have pairwise distinct elements.
pub law strictly_sorted_injective<T: Ord>(s: Seq<T>, i: Nat, j: Nat)
    requires is_strictly_sorted(s) && i < s.len() && j < s.len() && s.index_at(i) == s.index_at(j)
    ensures i == j
{
    if i < j {
        sorted_by_at(s, |a, b| a < b, i, j);
        by crush([T::cmp_eq, lt_irrefl])
    } else if j < i {
        sorted_by_at(s, |a, b| a < b, j, i);
        by crush([T::cmp_eq, lt_irrefl])
    } else {
        by lia
    }
}

/// Expanding `is_sort_of(r, s)` into `is_sorted(r) && is_perm(r, s)`.
#[simp]
pub law is_sort_of_iff<T: Ord>(r: Seq<T>, s: Seq<T>)
    ensures is_sort_of(r, s) <==> (is_sorted(r) && is_perm(r, s))
    by simp([is_sort_of]);

/// Sorting preserves length.
#[elim]
pub law is_sort_of_len<T: Ord>(r: Seq<T>, s: Seq<T>)
    requires is_sort_of(r, s)
    ensures r.len() == s.len()
    by crush([is_sort_of, perm_len]);

/// Sorting preserves element membership.
#[elim]
pub law is_sort_of_contains<T: Ord>(r: Seq<T>, s: Seq<T>, x: T)
    requires is_sort_of(r, s)
    ensures r.contains(x) == s.contains(x)
    by crush([is_sort_of, perm_contains]);

/// The first element of a non-empty sorted output is a global minimum of the input.
pub law is_sort_of_min<T: Ord>(r: Seq<T>, s: Seq<T>)
    requires is_sort_of(r, s) && s.len() > 0
    ensures forall i in 0..s.len() { r.index_at(0) <= s.index_at(i) }
    by crush([is_sort_of, is_sorted_le, perm_len, perm_contains]);

/// The last element of a non-empty sorted output is a global maximum of the input.
pub law is_sort_of_max<T: Ord>(r: Seq<T>, s: Seq<T>)
    requires is_sort_of(r, s) && s.len() > 0
    ensures forall i in 0..s.len() { s.index_at(i) <= r.index_at(r.len() - 1) }
    by crush([is_sort_of, is_sorted_le, perm_len, perm_contains]);

/// Two sorted permutations of each other are extensionally equal (uniqueness of sorting).
pub law sorted_perm_unique<T: Ord>(a: Seq<T>, b: Seq<T>)
    requires is_sorted(a) && is_sorted(b) && is_perm(a, b)
    ensures a == b
    decreases a.len()
{
    perm_len(a, b);
    if a.len() == 0 {
        by crush([Seq::ext])
    } else {
        assert a0_le_b0: a.index_at(0) <= b.index_at(0) by crush([is_sorted_le, perm_contains]);
        assert b0_le_a0: b.index_at(0) <= a.index_at(0) by crush([is_sorted_le, perm_contains]);
        assert head_eq: a.index_at(0) == b.index_at(0) by le_antisym(a.index_at(0), b.index_at(0));
        let ta = a.subrange(1, a.len());
        let tb = b.subrange(1, b.len());
        assert tail_perm: is_perm(ta, tb) by crush([head_eq, is_perm, perm_count, Seq::count]);
        is_sorted_suffix(a, 1);
        is_sorted_suffix(b, 1);
        sorted_perm_unique(ta, tb);
        by crush([head_eq, Seq::ext])
    }
}

/// Sort-specification completeness: `is_sorted(r) && is_perm(r, s)` uniquely determines `r`.
pub law is_sort_of_unique<T: Ord>(r1: Seq<T>, r2: Seq<T>, s: Seq<T>)
    requires is_sort_of(r1, s) && is_sort_of(r2, s)
    ensures r1 == r2
    by crush([is_sort_of, sorted_perm_unique, perm_symm, perm_trans]);

/// Every already-sorted sequence satisfies its own sort specification.
#[simp]
pub law is_sort_of_idempotent<T: Ord>(s: Seq<T>)
    requires is_sorted(s)
    ensures is_sort_of(s, s)
    by simp([is_sort_of, perm_refl]);
