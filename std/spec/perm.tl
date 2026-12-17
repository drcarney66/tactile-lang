//! Decidable sequence permutation predicate `is_perm` and algebra laws (`std/spec/perm.tl`).
//!
//! Defines decidable `is_perm(a, b) -> bool` on `Seq<T>` (`T: Eq`) and proves its exact
//! equivalence with multiset equality `Multiset::of_seq(a) == Multiset::of_seq(b)` and Lean's
//! `List.Perm` (`Seq::is_perm`), plus reflexivity, symmetry, transitivity, `swap`, `push`,
//! `cons`, concatenation, and subrange-replacement laws.

use crate::spec::multiset::Multiset;
use lang::cmp::Eq;
use lang::ghost_num::{Nat, Prop};
use lang::seq::Seq;
use lang::trans::{RelEq, Relation, Trans};
use tactics_api::attrs::{elim, simp};

/// Membership in `s` holds iff some index `i < s.len()` holds `x`.
law seq_contains_iff_index<T: Eq>(s: Seq<T>, x: T)
    ensures s.contains(x) <==> exists i: Nat { i < s.len() && s.index_at(i) == x }
    decreases s.len()
{
    if s.len() == 0 {
        by simp([Seq::contains])
    } else {
        seq_contains_iff_index(s.subrange(1, s.len()), x);
        by crush([Seq::contains])
    }
}

/// An element has positive count in `s` iff `s.contains(x)`.
law seq_count_pos_iff_contains<T: Eq>(s: Seq<T>, x: T)
    ensures (s.count(x) > 0) <==> s.contains(x)
    decreases s.len()
{
    if s.len() == 0 {
        by simp([Seq::count, Seq::contains])
    } else {
        seq_count_pos_iff_contains(s.subrange(1, s.len()), x);
        by crush([Seq::count, Seq::contains])
    }
}

/// Sequences with identical element counts have equal lengths.
law seq_len_eq_of_multiset_eq<T: Eq>(a: Seq<T>, b: Seq<T>)
    requires Multiset::of_seq(a) == Multiset::of_seq(b)
    ensures a.len() == b.len()
    decreases a.len()
{
    by then(induction(a), crush([Multiset::of_seq_cons, Multiset::count_of_seq, Multiset::count_insert, Seq::count]))
}

/// Decidable permutation relation on `Seq<T>` (`T: Eq`): every element occurring in either
/// sequence has identical multiplicity in `a` and `b`.
pub open(pub) ghost fn is_perm<T: Eq>(a: Seq<T>, b: Seq<T>) -> bool {
    (forall i in 0..a.len() { a.count(a.index_at(i)) == b.count(a.index_at(i)) })
        && (forall j in 0..b.len() { a.count(b.index_at(j)) == b.count(b.index_at(j)) })
}

/// Decidable `is_perm(a, b)` is equivalent to multiset equality `Multiset::of_seq(a) == Multiset::of_seq(b)`.
#[simp]
pub law is_perm_iff_multiset<T: Eq>(a: Seq<T>, b: Seq<T>)
    ensures is_perm(a, b) <==> Multiset::of_seq(a) == Multiset::of_seq(b)
{
    assert fwd: is_perm(a, b) ==> Multiset::of_seq(a) == Multiset::of_seq(b) by {
        assert pointwise: forall x: T { a.count(x) == b.count(x) } by {
            if a.contains(x) {
                seq_contains_iff_index(a, x);
                by crush([is_perm])
            } else if b.contains(x) {
                seq_contains_iff_index(b, x);
                by crush([is_perm])
            } else {
                seq_count_pos_iff_contains(a, x);
                seq_count_pos_iff_contains(b, x);
                by crush
            }
        };
        by crush([Multiset::ext, Multiset::count_of_seq, pointwise])
    };
    assert bwd: Multiset::of_seq(a) == Multiset::of_seq(b) ==> is_perm(a, b)
        by crush([is_perm, Multiset::count_of_seq]);
    by crush([fwd, bwd])
}

/// Bridges decidable `is_perm(a, b)` to `lang::seq::Seq::is_perm` (`List.Perm`).
pub law is_perm_iff_seq_perm<T: Eq>(a: Seq<T>, b: Seq<T>)
    ensures is_perm(a, b) <==> a.is_perm(b)
    by then(induction(a), crush([is_perm_iff_multiset, Multiset::of_seq_cons, Seq::is_perm]));

/// Reflexivity of `is_perm`.
#[simp]
pub law perm_refl<T: Eq>(a: Seq<T>)
    ensures is_perm(a, a)
    by simp([is_perm_iff_multiset]);

/// Symmetry of `is_perm`.
pub law perm_symm<T: Eq>(a: Seq<T>, b: Seq<T>)
    requires is_perm(a, b)
    ensures is_perm(b, a)
    by crush([is_perm_iff_multiset]);

/// Transitivity of `is_perm`.
pub law perm_trans<T: Eq>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires is_perm(a, b) && is_perm(b, c)
    ensures is_perm(a, c)
    by crush([is_perm_iff_multiset]);

/// Permutations preserve sequence length.
#[elim]
pub law perm_len<T: Eq>(a: Seq<T>, b: Seq<T>)
    requires is_perm(a, b)
    ensures a.len() == b.len()
    by crush([is_perm_iff_multiset, seq_len_eq_of_multiset_eq]);

/// Permutations preserve every element's multiplicity.
#[elim]
pub law perm_count<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    requires is_perm(a, b)
    ensures a.count(x) == b.count(x)
    by crush([is_perm_iff_multiset, Multiset::count_of_seq]);

/// Permutations preserve element membership.
#[elim]
pub law perm_contains<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    requires is_perm(a, b)
    ensures a.contains(x) == b.contains(x)
    by crush([perm_count(a, b, x), seq_count_pos_iff_contains(a, x), seq_count_pos_iff_contains(b, x)]);

/// Only the empty sequence is a permutation of `Seq::empty()`.
#[simp]
pub law perm_empty_iff<T: Eq>(a: Seq<T>)
    ensures is_perm(a, Seq::empty()) <==> a == Seq::empty()
    by crush([perm_len, perm_refl, Seq::ext]);

/// Exchanging two in-range elements yields a permutation of `s`.
#[simp]
pub law perm_swap<T: Eq>(s: Seq<T>, i: Nat, j: Nat)
    requires i < s.len() && j < s.len()
    ensures is_perm(s.swap(i, j), s)
    by simp([is_perm_iff_multiset, Multiset::of_seq_swap]);

/// Appending the same element preserves permutation equivalence.
pub law perm_push<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    requires is_perm(a, b)
    ensures is_perm(a.push(x), b.push(x))
    by crush([is_perm_iff_multiset, Multiset::of_seq_push]);

/// Prepending the same element preserves permutation equivalence.
pub law perm_cons<T: Eq>(a: Seq<T>, b: Seq<T>, x: T)
    requires is_perm(a, b)
    ensures is_perm(Seq::cons(x, a), Seq::cons(x, b))
    by crush([is_perm_iff_multiset, Multiset::of_seq_cons]);

/// Concatenation preserves permutation equivalence on both sides.
pub law perm_append<T: Eq>(a1: Seq<T>, a2: Seq<T>, b1: Seq<T>, b2: Seq<T>)
    requires is_perm(a1, a2) && is_perm(b1, b2)
    ensures is_perm(a1 ++ b1, a2 ++ b2)
    by crush([is_perm_iff_multiset, Multiset::of_seq_append]);

/// Left concatenation preserves permutation equivalence.
pub law perm_append_left<T: Eq>(c: Seq<T>, a: Seq<T>, b: Seq<T>)
    requires is_perm(a, b)
    ensures is_perm(c ++ a, c ++ b)
    by crush([perm_refl(c), perm_append(c, c, a, b)]);

/// Right concatenation preserves permutation equivalence.
pub law perm_append_right<T: Eq>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires is_perm(a, b)
    ensures is_perm(a ++ c, b ++ c)
    by crush([perm_refl(c), perm_append(a, b, c, c)]);

/// Concatenation commutes up to permutation: `is_perm(a ++ b, b ++ a)`.
pub law perm_append_comm<T: Eq>(a: Seq<T>, b: Seq<T>)
    ensures is_perm(a ++ b, b ++ a)
    by crush([is_perm_iff_multiset, Multiset::of_seq_append, Multiset::add_comm]);

/// Replacing a subrange `s[lo..hi]` with a permutation `mid` yields a permutation of `s`.
pub law perm_subrange_replace<T: Eq>(s: Seq<T>, mid: Seq<T>, lo: Nat, hi: Nat)
    requires lo <= hi && hi <= s.len()
    requires is_perm(mid, s.subrange(lo, hi))
    ensures is_perm((s.subrange(0, lo) ++ mid) ++ s.subrange(hi, s.len()), s)
{
    assert split: (s.subrange(0, lo) ++ s.subrange(lo, hi)) ++ s.subrange(hi, s.len()) == s
        by crush([Seq::ext, Seq::subrange, Seq::len_append]);
    assert p1: is_perm(s.subrange(0, lo) ++ mid, s.subrange(0, lo) ++ s.subrange(lo, hi))
        by perm_append_left(s.subrange(0, lo), mid, s.subrange(lo, hi));
    assert p2: is_perm(
        (s.subrange(0, lo) ++ mid) ++ s.subrange(hi, s.len()),
        (s.subrange(0, lo) ++ s.subrange(lo, hi)) ++ s.subrange(hi, s.len()),
    ) by perm_append_right(s.subrange(0, lo) ++ mid, s.subrange(0, lo) ++ s.subrange(lo, hi), s.subrange(hi, s.len()));
    by crush([split, p2])
}

/// `calc` relation carrier for permutation steps (`.is_perm(other)`).
pub ghost struct RelPerm;

impl<T: Eq> Relation<Seq<T>, Seq<T>> for RelPerm {
    open(pub) fn holds(a: Seq<T>, b: Seq<T>) -> Prop {
        is_perm(a, b)
    }
}

impl<T: Eq> Trans<Seq<T>, Seq<T>, Seq<T>, RelPerm> for RelPerm {
    type Out = RelPerm;
    law trans(a, b, c) {
        perm_trans(a, b, c) by crush([RelPerm::holds]);
        by crush([RelPerm::holds])
    }
}

impl<T: Eq> Trans<Seq<T>, Seq<T>, Seq<T>, RelEq> for RelPerm {
    type Out = RelPerm;
    law trans(a, b, c) by crush([RelPerm::holds, RelEq::holds]);
}
