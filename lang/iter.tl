//! Effect-polymorphic iteration traits and bounded-quantifier runners (`lang/iter.tl`).
//!
//! `Iterator` (`#[lang("iter")]`) carries an associated `effect E;` (omitted in pure `impl`s for
//! the empty row `()`) alongside ghost `seen()` and `remaining()` sequences so `for` loops decrease
//! `it.remaining().len()` automatically.

use crate::fnops::Fn;
use crate::ghost_num::Nat;
use crate::option::Option;
use crate::seq::Seq;

/// Stateful stream of `Self::Item` values with ghost progress sequences (`#[lang("iter")]`).
#[lang("iter")]
pub trait Iterator {
    /// Element type yielded by each step.
    type Item;

    /// Effect row performed by `next` (defaults to `()` when omitted in an `impl`).
    effect E;

    /// Prefix of elements already yielded by this iterator.
    ghost fn seen(&self) -> Seq<Self::Item>;

    /// Suffix of elements still to be yielded by this iterator.
    ghost fn remaining(&self) -> Seq<Self::Item>;

    /// Advances the iterator and returns the next element, or `Option::None` once exhausted.
    fn next(&mut self) -> (r: Option<Self::Item>) with Self::E
        ensures match r {
            Option::Some(x) => old(self).remaining().len() > 0 && x == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(x) && self.remaining() == old(self).remaining()[1..],
            Option::None => old(self).remaining().len() == 0 && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        };
}

/// Conversion into an `Iterator`, driving `for p in domain` and bounded quantifiers (`#[lang("into_iter")]`).
#[lang("into_iter")]
pub trait IntoIter {
    /// Element type yielded by `Self::IntoIter`.
    type Item;

    /// Concrete iterator produced by `into_iter`.
    type IntoIter: Iterator<Item = Self::Item>;

    /// Effect row performed when constructing the iterator (defaults to `()` when omitted).
    effect E;

    /// Full sequence of elements that `self.into_iter()` will yield.
    ghost fn items(&self) -> Seq<Self::Item>;

    /// Converts `self` into an iterator whose remaining sequence equals `self.items()`.
    fn into_iter(self) -> (it: Self::IntoIter) with Self::E
        ensures it.remaining() == self.items();
}

impl<I: Iterator> IntoIter for I {
    type Item = I::Item;
    type IntoIter = I;

    open(pub) ghost fn items(&self) -> Seq<I::Item> {
        self.remaining()
    }

    open(pub) fn into_iter(self) -> (it: I)
        ensures it.seen() == self.seen() && it.remaining() == self.remaining()
    {
        self
    }
}

/// Evaluates bounded universal quantifier `forall p in domain { pred(p) }` (`#[lang("forall_in")]`).
///
/// Short-circuits on the first element for which `pred` returns `false`.
#[lang("forall_in")]
pub fn forall_in<D: IntoIter, effect E, F: Fn(D::Item) -> bool with E>(domain: D, pred: F) -> (all: bool)
    with D::E + <D::IntoIter as Iterator>::E + E + D::IntoIter::Drop + F::Drop
    requires forall i: Nat { i < domain.items().len() ==> pred.requires(domain.items()[i]) }
    ensures all ==> forall i: Nat { i < domain.items().len() ==> pred.ensures(domain.items()[i], true) }
    ensures !all ==> exists i: Nat { i < domain.items().len() && pred.ensures(domain.items()[i], false) }
    exits exists i: Nat { i < domain.items().len() && pred.exits(domain.items()[i]) }
{
    let ghost items = domain.items();
    let ghost mut idx: Nat = 0;
    let mut it = domain.into_iter();
    while let Option::Some(x) = it.next()
        invariant idx <= items.len()
        invariant it.remaining() == items[idx..]
        invariant forall j: Nat { j < idx ==> pred.ensures(items[j], true) }
        decreases it.remaining().len()
    {
        if !pred(x) {
            return false;
        }
        ghost idx += 1;
    }
    true
}

/// Evaluates bounded existential quantifier `exists p in domain { pred(p) }` (`#[lang("exists_in")]`).
///
/// Short-circuits on the first element for which `pred` returns `true`.
#[lang("exists_in")]
pub fn exists_in<D: IntoIter, effect E, F: Fn(D::Item) -> bool with E>(domain: D, pred: F) -> (any: bool)
    with D::E + <D::IntoIter as Iterator>::E + E + D::IntoIter::Drop + F::Drop
    requires forall i: Nat { i < domain.items().len() ==> pred.requires(domain.items()[i]) }
    ensures any ==> exists i: Nat { i < domain.items().len() && pred.ensures(domain.items()[i], true) }
    ensures !any ==> forall i: Nat { i < domain.items().len() ==> pred.ensures(domain.items()[i], false) }
    exits exists i: Nat { i < domain.items().len() && pred.exits(domain.items()[i]) }
{
    let ghost items = domain.items();
    let ghost mut idx: Nat = 0;
    let mut it = domain.into_iter();
    while let Option::Some(x) = it.next()
        invariant idx <= items.len()
        invariant it.remaining() == items[idx..]
        invariant forall j: Nat { j < idx ==> pred.ensures(items[j], false) }
        decreases it.remaining().len()
    {
        if pred(x) {
            return true;
        }
        ghost idx += 1;
    }
    false
}
