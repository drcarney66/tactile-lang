//! Contiguous slice operations, `View` impl, `SliceIter`, range `IndexMut`, and sort/search (`std/slice.tl`).
//!
//! Builds on `lang::slice`'s primitives (`len`, `is_empty`, `get`, `get_unchecked`, `sub_slice`,
//! `update_unchecked`, `sub_slice_unchecked`, `Index`/`IndexMut` on `usize` and `Range<usize>`)
//! by adding `impl<T> View for [T]`, `SliceIter<T>` and `IntoIter` for `&[T]`,
//! remaining range `Index`/`IndexMut` impls with intrinsic `&mut [T]` length preservation,
//! `swap`, `split_at`, closure-scoped
//! `split_at_mut`, `update_each`, `reverse`, `rotate_left`/`rotate_right`, `copy_from_slice`,
//! `pub open(pub) fn is_sorted(&self) -> bool`, `binary_search`, `sort`,
//! and slice view/sortedness/permutation laws.

use crate::cmp::View;
use crate::iter::{DoubleEndedIterator, ExactSizeIterator, IntoIter, Iterator, seq_rev};
use crate::spec::perm::{is_perm, perm_swap};
use crate::spec::sorted::{is_sorted as seq_is_sorted, is_sorted_adj, is_sorted_iff_adj, is_sorted_le};
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::fnops::{FnMut, FnOnce};
use lang::ghost_num::{Int, Nat};
use lang::int::usize;
use lang::ops::{Index, IndexMut};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::range::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use lang::result::Result;
use lang::seq::Seq;
use tactics_api::attrs::simp;

// ---- Ghost view helpers and `impl View for [T]` -----------------------------------------------------

/// Builds `Seq<T>` from the first `k <= xs.len()` elements of slice `xs`.
pub open(pub) ghost fn slice_view_prefix<T>(xs: &[T], k: usize) -> (s: Seq<T>)
    requires k <= xs.len()
    ensures s.len() == (k as Nat) && forall i in 0usize..k { s.index_at(i as Nat) == xs[i] }
    decreases k
{
    if k == 0usize {
        Seq::empty()
    } else {
        slice_view_prefix(xs, k - 1usize).push(xs[k - 1usize])
    }
}

/// Builds `Seq<&T>` of element references over `xs[lo..hi]`.
pub open(pub) ghost fn slice_ref_seq<T>(xs: &[T], lo: usize, hi: usize) -> (s: Seq<&T>)
    requires lo <= hi && hi <= xs.len()
    ensures s.len() == ((hi - lo) as Nat)
    ensures forall i in 0usize..(hi - lo) { *s.index_at(i as Nat) == xs[lo + i] }
    decreases hi - lo
{
    if lo == hi {
        Seq::empty()
    } else {
        Seq::cons(&xs[lo], slice_ref_seq(xs, lo + 1usize, hi))
    }
}

impl<T> View for [T] {
    ghost type V = Seq<T>;

    open(pub) ghost fn view(&self) -> (s: Seq<T>)
        ensures s.len() == (self.len() as Nat)
        ensures forall i in 0usize..self.len() { s.index_at(i as Nat) == self[i] }
    {
        slice_view_prefix(self, self.len())
    }
}

// ---- Slice iterator (`SliceIter<T>`) and `IntoIter for &[T]` ----------------------------------------

/// Pure double-ended exact-size iterator yielding `&T` references from a slice `&[T]`.
pub struct SliceIter<T> {
    slice: &[T],
    pos: usize,
    end: usize,
} invariant {
    self.pos <= self.end && self.end <= self.slice.len()
}

impl<T> SliceIter<T> {
    /// Creates an iterator spanning all elements of `slice`.
    pub fn new(slice: &[T]) -> (it: SliceIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == slice_ref_seq(slice, 0usize, slice.len())
    {
        SliceIter { slice, pos: 0usize, end: slice.len() }
    }

    /// Borrows the remaining uniterated sub-slice `&[T]`.
    pub fn as_slice(&self) -> (s: &[T]) from *self
        ensures (s.len() as Nat) == self.remaining().len()
    {
        self.slice.sub_slice(self.pos, self.end)
    }
}

impl<T> Copy for SliceIter<T> {
    open fn copy(&self) -> (r: SliceIter<T>) from *self
        ensures r == *self
    {
        SliceIter { slice: self.slice, pos: self.pos, end: self.end }
    }
}

impl<T> Iterator for SliceIter<T> {
    type Item = &T;

    ghost fn seen(&self) -> Seq<&T> {
        slice_ref_seq(self.slice, 0usize, self.pos)
    }

    ghost fn remaining(&self) -> Seq<&T> {
        slice_ref_seq(self.slice, self.pos, self.end)
    }

    fn next(&mut self) -> (r: Option<&T>) {
        if self.pos == self.end {
            Option::None
        } else {
            let elem = &self.slice[self.pos];
            self.pos += 1usize;
            Option::Some(elem)
        }
    }
}

impl<T> DoubleEndedIterator for SliceIter<T> {
    fn next_back(&mut self) -> (r: Option<&T>) {
        if self.pos == self.end {
            Option::None
        } else {
            self.end -= 1usize;
            Option::Some(&self.slice[self.end])
        }
    }
}

impl<T> ExactSizeIterator for SliceIter<T> {
    open fn len(&self) -> (n: usize) {
        self.end - self.pos
    }
}

impl<T> IntoIter for &[T] {
    type Item = &T;
    type IntoIter = SliceIter<T>;

    open(pub) ghost fn items(&self) -> Seq<&T> {
        slice_ref_seq(*self, 0usize, self.len())
    }

    fn into_iter(self) -> (it: SliceIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == self.items()
    {
        SliceIter::new(self)
    }
}

// ---- Additional range `Index` and `IndexMut` impls on `[T]` -----------------------------------------

impl<T> Index<RangeInclusive<usize>> for [T] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeInclusive<usize>) -> (ok: bool)
        ensures ok <==> (!r.is_exhausted() && *r.start() <= *r.end() && *r.end() < self.len())
    {
        !r.is_exhausted() && *r.start() <= *r.end() && *r.end() < self.len()
    }

    fn index(&self, r: RangeInclusive<usize>) -> (s: &[T])
        ensures s.len() == (*r.end() - *r.start()) + 1usize
        ensures s.view() == self.view().subrange(*r.start() as Nat, (*r.end() as Nat) + 1)
    {
        self.sub_slice(*r.start(), *r.end() + 1usize)
    }
}

impl<T> IndexMut<RangeInclusive<usize>> for [T] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeInclusive<usize>,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        ensures self.view().subrange(0, *r.start() as Nat) == old(self).view().subrange(0, *r.start() as Nat)
        ensures self.view().subrange((*r.end() as Nat) + 1, self.len() as Nat)
            == old(self).view().subrange((*r.end() as Nat) + 1, old(self).len() as Nat)
        exits self.len() == old(self).len()
        exits self.view().subrange(0, *r.start() as Nat) == old(self).view().subrange(0, *r.start() as Nat)
        exits self.view().subrange((*r.end() as Nat) + 1, self.len() as Nat)
            == old(self).view().subrange((*r.end() as Nat) + 1, old(self).len() as Nat)
    {
        IndexMut::update(self, Range { start: *r.start(), end: *r.end() + 1usize }, f)
    }
}

impl<T> Index<RangeToInclusive<usize>> for [T] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeToInclusive<usize>) -> (ok: bool)
        ensures ok <==> (r.end < self.len())
    {
        r.end < self.len()
    }

    fn index(&self, r: RangeToInclusive<usize>) -> (s: &[T])
        ensures s.len() == r.end + 1usize
        ensures s.view() == self.view().subrange(0, (r.end as Nat) + 1)
    {
        self.sub_slice(0usize, r.end + 1usize)
    }
}

impl<T> IndexMut<RangeToInclusive<usize>> for [T] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeToInclusive<usize>,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        ensures self.view().subrange((r.end as Nat) + 1, self.len() as Nat)
            == old(self).view().subrange((r.end as Nat) + 1, old(self).len() as Nat)
        exits self.len() == old(self).len()
        exits self.view().subrange((r.end as Nat) + 1, self.len() as Nat)
            == old(self).view().subrange((r.end as Nat) + 1, old(self).len() as Nat)
    {
        IndexMut::update(self, Range { start: 0usize, end: r.end + 1usize }, f)
    }
}

impl<T> IndexMut<RangeFrom<usize>> for [T] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeFrom<usize>,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        ensures self.view().subrange(0, r.start as Nat) == old(self).view().subrange(0, r.start as Nat)
        exits self.len() == old(self).len()
        exits self.view().subrange(0, r.start as Nat) == old(self).view().subrange(0, r.start as Nat)
    {
        let end = self.len();
        IndexMut::update(self, Range { start: r.start, end }, f)
    }
}

impl<T> IndexMut<RangeTo<usize>> for [T] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeTo<usize>,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        ensures self.view().subrange(r.end as Nat, self.len() as Nat)
            == old(self).view().subrange(r.end as Nat, old(self).len() as Nat)
        exits self.len() == old(self).len()
        exits self.view().subrange(r.end as Nat, self.len() as Nat)
            == old(self).view().subrange(r.end as Nat, old(self).len() as Nat)
    {
        IndexMut::update(self, Range { start: 0usize, end: r.end }, f)
    }
}

impl<T> IndexMut<RangeFull> for [T] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        _r: RangeFull,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        exits self.len() == old(self).len()
    {
        f(self)
    }
}

// ---- Low-level disjoint mutable-split primitive and heap-sort helpers -------------------------------

/// Kernel specification for closure-scoped disjoint mutable slice split at `mid`.
#[kernel("Slice.splitAtMut")]
pub ghost fn kernel_slice_split_at_mut<T, R, effect E, F: FnOnce(&mut [T], &mut [T]) -> R with E>(
    xs: Seq<T>,
    mid: usize,
    f: F,
) -> (Seq<T>, R);

/// Cross-crate transparent specification for `[T]::split_at_mut`.
pub open(pub) ghost fn slice_split_at_mut_def<T, R, effect E, F: FnOnce(&mut [T], &mut [T]) -> R with E>(
    xs: Seq<T>,
    mid: usize,
    f: F,
) -> (Seq<T>, R) {
    kernel_slice_split_at_mut::<T, R, E, F>(xs, mid, f)
}

#[ext_op(slice_split_at_mut_def)]
fn prim_slice_split_at_mut<T, R, effect E, F: FnOnce(&mut [T], &mut [T]) -> R with E>(
    xs: &mut [T],
    mid: usize,
    f: F,
) -> (r: R) with E
    requires mid <= xs.len()
    requires f.requires(
        xs.view().subrange(0, mid as Nat),
        xs.view().subrange(mid as Nat, xs.len() as Nat),
    )
    ensures xs.len() == old(xs).len()
    ensures f.ensures(
        old(xs).view().subrange(0, mid as Nat),
        old(xs).view().subrange(mid as Nat, old(xs).len() as Nat),
        xs.view().subrange(0, mid as Nat),
        xs.view().subrange(mid as Nat, xs.len() as Nat),
        r,
    )
    exits xs.len() == old(xs).len()
    exits f.exits(
        old(xs).view().subrange(0, mid as Nat),
        old(xs).view().subrange(mid as Nat, old(xs).len() as Nat),
        xs.view().subrange(0, mid as Nat),
        xs.view().subrange(mid as Nat, xs.len() as Nat),
    );

/// Ghost max-heap invariant on `s[lo..end]`: every in-range child is `<=` its parent.
ghost fn is_max_heap<T: Ord>(s: Seq<T>, lo: Nat, end: Nat) -> bool
    requires lo <= end && end <= s.len()
{
    forall k in lo..end {
        ((2 * k + 1 < end) ==> (s.index_at(2 * k + 1) <= s.index_at(k)))
            && ((2 * k + 2 < end) ==> (s.index_at(2 * k + 2) <= s.index_at(k)))
    }
}

/// Restores the max-heap invariant on `xs[start..end]` assuming `xs[(start + 1)..end]` is a max-heap.
fn sift_down<T: Ord>(xs: &mut [T], start: usize, end: usize)
    requires start < end && end <= xs.len()
    requires is_max_heap(xs.view(), (start as Nat) + 1, end as Nat)
    ensures xs.len() == old(xs).len()
    ensures is_perm(xs.view(), old(xs).view())
    ensures is_max_heap(xs.view(), start as Nat, end as Nat)
    ensures forall j in end..xs.len() { xs[j] == old(xs)[j] }
{
    let mut root = start;
    while root < end / 2usize
        invariant xs.len() == old(xs).len()
        invariant start <= root && root < end && end <= xs.len()
        invariant is_perm(xs.view(), old(xs).view())
        invariant forall j in end..xs.len() { xs[j] == old(xs)[j] }
        invariant forall k in (start as Nat)..(end as Nat) {
            k != (root as Nat) ==> (
                ((2 * k + 1 < (end as Nat)) ==> (xs.view().index_at(2 * k + 1) <= xs.view().index_at(k)))
                    && ((2 * k + 2 < (end as Nat)) ==> (xs.view().index_at(2 * k + 2) <= xs.view().index_at(k)))
            )
        }
        invariant ((root as Nat) > (start as Nat) && ((root as Nat) - 1) / 2 >= (start as Nat)) ==> (
            ((2 * (root as Nat) + 1 < (end as Nat))
                ==> (xs.view().index_at(2 * (root as Nat) + 1) <= xs.view().index_at(((root as Nat) - 1) / 2)))
                && ((2 * (root as Nat) + 2 < (end as Nat))
                    ==> (xs.view().index_at(2 * (root as Nat) + 2) <= xs.view().index_at(((root as Nat) - 1) / 2)))
        )
        decreases end - root
    {
        let left = (2usize * root) + 1usize;
        let mut largest = root;
        if xs[largest] < xs[left] {
            largest = left;
        }
        if left + 1usize < end && xs[largest] < xs[left + 1usize] {
            largest = left + 1usize;
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
    }
}

// ---- Core slice methods (`impl<T> [T]`) -------------------------------------------------------------

impl<T> [T] {
    /// Borrows the first element of `self`, or `None` when empty.
    pub fn first(&self) -> (r: Option<&T>)
        ensures match r {
            Option::Some(v) => self.len() > 0usize && *v == self[0usize],
            Option::None => self.len() == 0usize,
        }
    {
        if self.len() == 0usize { Option::None } else { Option::Some(&self[0usize]) }
    }

    /// Borrows the last element of `self`, or `None` when empty.
    pub fn last(&self) -> (r: Option<&T>)
        ensures match r {
            Option::Some(v) => self.len() > 0usize && *v == self[self.len() - 1usize],
            Option::None => self.len() == 0usize,
        }
    {
        if self.len() == 0usize { Option::None } else { Option::Some(&self[self.len() - 1usize]) }
    }

    /// Splits the first element and the remaining suffix, or returns `None` if empty.
    pub fn split_first(&self) -> (r: Option<(&T, &[T])>)
        ensures match r {
            Option::Some((hd, tl)) => self.len() > 0usize && *hd == self[0usize]
                && tl.view() == self.view().subrange(1, self.len() as Nat),
            Option::None => self.len() == 0usize,
        }
    {
        if self.len() == 0usize {
            Option::None
        } else {
            Option::Some((&self[0usize], self.sub_slice(1usize, self.len())))
        }
    }

    /// Splits the last element and the preceding prefix, or returns `None` if empty.
    pub fn split_last(&self) -> (r: Option<(&T, &[T])>)
        ensures match r {
            Option::Some((last, init)) => self.len() > 0usize && *last == self[self.len() - 1usize]
                && init.view() == self.view().subrange(0, (self.len() - 1usize) as Nat),
            Option::None => self.len() == 0usize,
        }
    {
        if self.len() == 0usize {
            Option::None
        } else {
            let n = self.len() - 1usize;
            Option::Some((&self[n], self.sub_slice(0usize, n)))
        }
    }

    /// Divides `self` into two contiguous sub-slices `(&self[..mid], &self[mid..])`.
    pub fn split_at(&self, mid: usize) -> (lo: &[T], hi: &[T])
        requires mid <= self.len()
        ensures lo.len() == mid && hi.len() == self.len() - mid
        ensures lo.view() == self.view().subrange(0, mid as Nat)
        ensures hi.view() == self.view().subrange(mid as Nat, self.len() as Nat)
        ensures lo.view() ++ hi.view() == self.view()
    {
        (self.sub_slice(0usize, mid), self.sub_slice(mid, self.len()))
    }

    /// Closure-scoped mutable split of `&mut self` at `mid` (replaces returning `(&mut [T], &mut [T])`
    /// under second-class `&mut`, preserving both half lengths intrinsically).
    pub fn split_at_mut<R, effect E, F: FnOnce(&mut [T], &mut [T]) -> R with E>(
        &mut self,
        mid: usize,
        f: F,
    ) -> (r: R) with E
        requires mid <= self.len()
        requires f.requires(
            self.view().subrange(0, mid as Nat),
            self.view().subrange(mid as Nat, self.len() as Nat),
        )
        ensures self.len() == old(self).len()
        ensures f.ensures(
            old(self).view().subrange(0, mid as Nat),
            old(self).view().subrange(mid as Nat, old(self).len() as Nat),
            self.view().subrange(0, mid as Nat),
            self.view().subrange(mid as Nat, self.len() as Nat),
            r,
        )
        exits self.len() == old(self).len()
        exits f.exits(
            old(self).view().subrange(0, mid as Nat),
            old(self).view().subrange(mid as Nat, old(self).len() as Nat),
            self.view().subrange(0, mid as Nat),
            self.view().subrange(mid as Nat, self.len() as Nat),
        )
    {
        prim_slice_split_at_mut::<T, R, E, F>(self, mid, f)
    }

    /// Applies `f(&mut self[i])` to every element in order (replaces `iter_mut`).
    pub fn update_each<effect E, F: FnMut(&mut T) -> () with E>(
        &mut self,
        mut f: F,
    ) with E + F::Drop
        requires forall i in 0usize..self.len() { f.requires(self[i]) }
        ensures self.len() == old(self).len()
        ensures forall i in 0usize..self.len() { f.ensures(old(self)[i], self[i], ()) }
        exits self.len() == old(self).len()
    {
        for i in 0usize..self.len()
            invariant self.len() == old(self).len()
            invariant forall j in 0usize..i { f.ensures(old(self)[j], self[j], ()) }
            invariant forall j in i..self.len() { self[j] == old(self)[j] }
        {
            IndexMut::update(self, i, |elem| f(elem));
        }
    }

    /// Returns a pure iterator yielding `&T` references over all elements of `self`.
    pub fn iter(&self) -> (it: SliceIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == slice_ref_seq(self, 0usize, self.len())
    {
        SliceIter::new(self)
    }

    /// Exchanges elements at indices `a` and `b` in place without allocation.
    pub fn swap(&mut self, a: usize, b: usize)
        requires a < self.len() && b < self.len()
        ensures self.len() == old(self).len()
        ensures self.view() == old(self).view().swap(a as Nat, b as Nat)
    {
        if a == b {
            return;
        }
        let lo = if a < b { a } else { b };
        let hi = if a < b { b } else { a };
        self.split_at_mut(hi, |left, right| {
            IndexMut::update(left, lo, |x| {
                IndexMut::update(right, 0usize, |y| {
                    crate::mem::swap(x, y);
                });
            });
        });
    }

    /// Reverses the order of elements in `self` in place.
    pub fn reverse(&mut self)
        ensures self.len() == old(self).len()
        ensures self.view() == seq_rev(old(self).view())
    {
        let n = self.len();
        let mut lo: usize = 0usize;
        let mut hi: usize = n;
        while hi - lo > 1usize
            invariant self.len() == old(self).len() && self.len() == n
            invariant lo <= hi && hi <= n && (n - hi) == lo
            invariant forall j in 0usize..lo { self[j] == old(self)[(n - 1usize) - j] }
            invariant forall j in hi..n { self[j] == old(self)[(n - 1usize) - j] }
            invariant forall j in lo..hi { self[j] == old(self)[j] }
            decreases hi - lo
        {
            hi -= 1usize;
            self.swap(lo, hi);
            lo += 1usize;
        }
    }

    /// Rotates `self` left in place by `mid` positions (`s[mid..] ++ s[..mid]`).
    pub fn rotate_left(&mut self, mid: usize)
        requires mid <= self.len()
        ensures self.len() == old(self).len()
        ensures self.view()
            == old(self).view().subrange(mid as Nat, old(self).len() as Nat)
                ++ old(self).view().subrange(0, mid as Nat)
    {
        let n = self.len();
        if mid == 0usize || mid == n {
            return;
        }
        IndexMut::update(self, Range { start: 0usize, end: mid }, |s| s.reverse());
        IndexMut::update(self, Range { start: mid, end: n }, |s| s.reverse());
        self.reverse();
    }

    /// Rotates `self` right in place by `k` positions (`s[n - k..] ++ s[..n - k]`).
    pub fn rotate_right(&mut self, k: usize)
        requires k <= self.len()
        ensures self.len() == old(self).len()
        ensures self.view()
            == old(self).view().subrange((old(self).len() - k) as Nat, old(self).len() as Nat)
                ++ old(self).view().subrange(0, (old(self).len() - k) as Nat)
    {
        let mid = self.len() - k;
        self.rotate_left(mid);
    }

    /// Fills every slot of `self` with values produced sequentially by `f()`.
    pub fn fill_with<effect E, F: FnMut() -> T with E>(
        &mut self,
        mut f: F,
    ) with E + T::Drop + F::Drop
        requires f.requires()
        ensures self.len() == old(self).len()
        ensures forall i in 0usize..self.len() { f.ensures(self[i]) }
        exits self.len() == old(self).len()
    {
        for i in 0usize..self.len()
            invariant self.len() == old(self).len()
            invariant forall j in 0usize..i { f.ensures(self[j]) }
        {
            let v = f();
            self[i] = v;
        }
    }

    /// Returns `true` iff every adjacent pair satisfies `compare(&self[i - 1], &self[i])`.
    pub fn is_sorted_by<effect E, F: FnMut(&T, &T) -> bool with E>(
        &self,
        mut compare: F,
    ) -> (ok: bool) with E + F::Drop
        requires forall i in 1usize..self.len() { compare.requires(&self[i - 1usize], &self[i]) }
        ensures ok ==> forall i in 1usize..self.len() { compare.ensures(&self[i - 1usize], &self[i], true) }
        ensures !ok ==> exists i in 1usize..self.len() { compare.ensures(&self[i - 1usize], &self[i], false) }
        exits exists i in 1usize..self.len() { compare.exits(&self[i - 1usize], &self[i]) }
    {
        for i in 1usize..self.len()
            invariant forall j in 1usize..i { compare.ensures(&self[j - 1usize], &self[j], true) }
        {
            if !compare(&self[i - 1usize], &self[i]) {
                return false;
            }
        }
        true
    }

    /// Binary searches `self` using a comparator `f(&elem)` returning `Less`/`Equal`/`Greater` relative to the target.
    pub fn binary_search_by<effect E, F: FnMut(&T) -> Ordering with E>(
        &self,
        mut f: F,
    ) -> (r: Result<usize, usize>) with E + F::Drop
        requires forall i in 0usize..self.len() { f.requires(&self[i]) }
        ensures match r {
            Result::Ok(i) => i < self.len() && f.ensures(&self[i], Ordering::Equal),
            Result::Err(ins) => ins <= self.len(),
        }
        exits exists i in 0usize..self.len() { f.exits(&self[i]) }
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.len();
        while lo < hi
            invariant lo <= hi && hi <= self.len()
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match f(&self[mid]) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Result::Ok(mid),
            }
        }
        Result::Err(lo)
    }

    /// Returns the index of the partition point according to monotone predicate `pred`.
    pub fn partition_point<effect E, P: FnMut(&T) -> bool with E>(
        &self,
        mut pred: P,
    ) -> (idx: usize) with E + P::Drop
        requires forall i in 0usize..self.len() { pred.requires(&self[i]) }
        ensures idx <= self.len()
        exits exists i in 0usize..self.len() { pred.exits(&self[i]) }
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.len();
        while lo < hi
            invariant lo <= hi && hi <= self.len()
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            if pred(&self[mid]) {
                lo = mid + 1usize;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// Sorts `self` in place according to custom comparator `compare`.
    pub fn sort_by<effect E, F: FnMut(&T, &T) -> Ordering with E>(
        &mut self,
        mut compare: F,
    ) with E + F::Drop
        requires forall a: T, b: T { compare.requires(&a, &b) }
        ensures self.len() == old(self).len()
        ensures is_perm(self.view(), old(self).view())
        exits self.len() == old(self).len()
    {
        let n = self.len();
        if n <= 1usize {
            return;
        }
        for i in 1usize..n
            invariant self.len() == old(self).len() && self.len() == n
            invariant is_perm(self.view(), old(self).view())
        {
            let mut j: usize = i;
            while j > 0usize
                invariant self.len() == n && j <= i && i < n
                invariant is_perm(self.view(), old(self).view())
                decreases j
            {
                if compare(&self[j], &self[j - 1usize]) == Ordering::Less {
                    self.swap(j - 1usize, j);
                    j -= 1usize;
                } else {
                    break;
                }
            }
        }
    }
}

impl<T: Copy> [T] {
    /// Overwrites every element of `self` with `value.copy()`.
    pub fn fill(&mut self, value: T)
        ensures self.len() == old(self).len()
        ensures self.view() == Seq::filled(self.len() as Nat, value)
    {
        for i in 0usize..self.len()
            invariant self.len() == old(self).len()
            invariant forall j in 0usize..i { self[j] == value }
        {
            self[i] = value.copy();
        }
    }

    /// Copies all elements from `src` into `self` (`requires self.len() == src.len()`).
    pub fn copy_from_slice(&mut self, src: &[T])
        requires self.len() == src.len()
        ensures self.len() == old(self).len()
        ensures self.view() == src.view()
    {
        for i in 0usize..self.len()
            invariant self.len() == old(self).len() && self.len() == src.len()
            invariant forall j in 0usize..i { self[j] == src[j] }
        {
            self[i] = src[i].copy();
        }
    }

    /// Copies the elements in `src` to `dest..dest + (src.end - src.start)` within `self`, handling overlap.
    pub fn copy_within(&mut self, src: Range<usize>, dest: usize)
        requires src.start <= src.end && src.end <= self.len()
        requires (dest as Int) + ((src.end - src.start) as Int) <= (self.len() as Int)
        ensures self.len() == old(self).len()
        ensures forall j in 0usize..(src.end - src.start) { self[dest + j] == old(self)[src.start + j] }
        ensures forall j in 0usize..dest { self[j] == old(self)[j] }
        ensures forall j in (dest + (src.end - src.start))..self.len() { self[j] == old(self)[j] }
    {
        let count = src.end - src.start;
        if count == 0usize || dest == src.start {
            return;
        }
        if dest < src.start {
            for i in 0usize..count
                invariant self.len() == old(self).len()
                invariant forall j in 0usize..i { self[dest + j] == old(self)[src.start + j] }
                invariant forall j in i..count { self[src.start + j] == old(self)[src.start + j] }
                invariant forall j in 0usize..dest { self[j] == old(self)[j] }
                invariant forall j in (dest + count)..self.len() { self[j] == old(self)[j] }
            {
                let v = self[src.start + i].copy();
                self[dest + i] = v;
            }
        } else {
            let mut i = count;
            while i > 0usize
                invariant self.len() == old(self).len() && i <= count
                invariant forall j in i..count { self[dest + j] == old(self)[src.start + j] }
                invariant forall j in 0usize..i { self[src.start + j] == old(self)[src.start + j] }
                invariant forall j in 0usize..dest { self[j] == old(self)[j] }
                invariant forall j in (dest + count)..self.len() { self[j] == old(self)[j] }
                decreases i
            {
                i -= 1usize;
                let v = self[src.start + i].copy();
                self[dest + i] = v;
            }
        }
    }
}

impl<T: Eq> [T] {
    /// Returns `true` iff `self` contains an element equal to `*x`.
    pub fn contains(&self, x: &T) -> (found: bool)
        ensures found == self.view().contains(*x)
    {
        for i in 0usize..self.len()
            invariant forall j in 0usize..i { self[j] != *x }
        {
            if self[i] == *x {
                return true;
            }
        }
        false
    }

    /// Returns `true` iff `needle` is a prefix of `self`.
    pub fn starts_with(&self, needle: &[T]) -> (ok: bool)
        ensures ok <==> (needle.len() <= self.len() && self.view().subrange(0, needle.len() as Nat) == needle.view())
    {
        if needle.len() > self.len() {
            return false;
        }
        self.sub_slice(0usize, needle.len()) == needle
    }

    /// Returns `true` iff `needle` is a suffix of `self`.
    pub fn ends_with(&self, needle: &[T]) -> (ok: bool)
        ensures ok <==> (needle.len() <= self.len()
            && self.view().subrange((self.len() - needle.len()) as Nat, self.len() as Nat) == needle.view())
    {
        if needle.len() > self.len() {
            return false;
        }
        let start = self.len() - needle.len();
        self.sub_slice(start, self.len()) == needle
    }
}

impl<T: Ord> [T] {
    /// Returns `true` iff every adjacent pair of elements in `self` is in non-decreasing order.
    pub open(pub) fn is_sorted(&self) -> bool {
        forall i in 1usize..self.len() { self[i - 1usize] <= self[i] }
    }

    /// Binary searches a sorted slice for `*x`, returning `Ok(idx)` when found or `Err(ins)` where
    /// `*x` could be inserted while preserving sorted order.
    pub fn binary_search(&self, x: &T) -> (r: Result<usize, usize>)
        requires self.is_sorted()
        ensures match r {
            Result::Ok(i) => i < self.len() && self[i] == *x,
            Result::Err(ins) => ins <= self.len()
                && (forall j in 0usize..ins { self[j] < *x })
                && (forall j in ins..self.len() { *x < self[j] }),
        }
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.len();
        while lo < hi
            invariant lo <= hi && hi <= self.len()
            invariant forall j in 0usize..lo { self[j] < *x }
            invariant forall j in hi..self.len() { *x < self[j] }
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self[mid].cmp(x) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Result::Ok(mid),
            }
        }
        Result::Err(lo)
    }

    /// Sorts `self` in non-decreasing order in place (stable), preserving element multiplicities.
    pub fn sort(&mut self)
        ensures self.len() == old(self).len()
        ensures self.is_sorted()
        ensures is_perm(self.view(), old(self).view())
    {
        let n = self.len();
        if n <= 1usize {
            return;
        }
        for i in 1usize..n
            invariant self.len() == old(self).len() && self.len() == n
            invariant forall k in 1usize..i { self[k - 1usize] <= self[k] }
            invariant is_perm(self.view(), old(self).view())
        {
            let mut j: usize = i;
            while j > 0usize && self[j] < self[j - 1usize]
                invariant self.len() == n && j <= i && i < n
                invariant is_perm(self.view(), old(self).view())
                invariant forall k in 1usize..j { self[k - 1usize] <= self[k] }
                invariant forall k in (j + 1usize)..(i + 1usize) { self[k - 1usize] <= self[k] }
                invariant (j > 0usize && j < i) ==> self[j - 1usize] <= self[j + 1usize]
                decreases j
            {
                self.swap(j - 1usize, j);
                j -= 1usize;
            }
        }
    }

    /// Sorts `self` in non-decreasing order in place without preserving relative order of equal keys.
    pub fn sort_unstable(&mut self)
        ensures self.len() == old(self).len()
        ensures self.is_sorted()
        ensures is_perm(self.view(), old(self).view())
    {
        let n = self.len();
        if n <= 1usize {
            return;
        }
        let mut start = n / 2usize;
        while start > 0usize
            invariant self.len() == old(self).len() && self.len() == n
            invariant start <= n / 2usize
            invariant is_perm(self.view(), old(self).view())
            invariant is_max_heap(self.view(), start as Nat, n as Nat)
            decreases start
        {
            start -= 1usize;
            sift_down(self, start, n);
        }
        let mut end = n;
        while end > 1usize
            invariant self.len() == old(self).len() && self.len() == n
            invariant 1usize <= end && end <= n
            invariant is_perm(self.view(), old(self).view())
            invariant is_max_heap(self.view(), 0, end as Nat)
            invariant forall a in 0usize..end, b in end..n { self[a] <= self[b] }
            invariant forall k in ((end as Nat) + 1)..(n as Nat) {
                self.view().index_at(k - 1) <= self.view().index_at(k)
            }
            decreases end
        {
            end -= 1usize;
            self.swap(0usize, end);
            sift_down(self, 0usize, end);
        }
    }
}

// ---- Free slice constructors ------------------------------------------------------------------------

/// Converts a shared reference `&T` into a one-element slice `&[T]`.
pub fn from_ref<T>(s: &T) -> (xs: &[T])
    ensures xs.len() == 1usize && xs[0usize] == *s
{
    crate::array::from_ref(s).as_slice()
}

// ---- Slice view, sortedness, and permutation laws ---------------------------------------------------

/// `xs.view().len()` equals `xs.len() as Nat`.
#[simp]
pub law slice_view_len<T>(xs: &[T])
    ensures xs.view().len() == (xs.len() as Nat)
    by crush([<[T] as View>::view, slice_view_prefix]);

/// Indexing `xs.view()` at `i < xs.len()` agrees with `xs[i]`.
#[simp]
pub law slice_view_index<T>(xs: &[T], i: usize)
    requires i < xs.len()
    ensures xs.view().index_at(i as Nat) == xs[i]
    by crush([<[T] as View>::view, slice_view_prefix]);

/// `xs.sub_slice(lo, hi).view()` equals `xs.view().subrange(lo as Nat, hi as Nat)`.
#[simp]
pub law slice_sub_slice_view<T>(xs: &[T], lo: usize, hi: usize)
    requires lo <= hi && hi <= xs.len()
    ensures xs.sub_slice(lo, hi).view() == xs.view().subrange(lo as Nat, hi as Nat)
    by crush([Seq::ext, slice_view_len, slice_view_index]);

/// `xs.is_sorted()` is equivalent to pairwise `std::spec::sorted::is_sorted(xs.view())`.
#[simp]
pub law slice_is_sorted_iff_seq<T: Ord>(xs: &[T])
    ensures xs.is_sorted() <==> seq_is_sorted(xs.view())
    by crush([<[T]>::is_sorted, is_sorted_adj, is_sorted_iff_adj(xs.view()), slice_view_len, slice_view_index]);

/// Pointwise monotonicity of a sorted slice (`i <= j < xs.len() ==> xs[i] <= xs[j]`).
pub law slice_is_sorted_le<T: Ord>(xs: &[T], i: usize, j: usize)
    requires xs.is_sorted() && i <= j && j < xs.len()
    ensures xs[i] <= xs[j]
    by crush([slice_is_sorted_iff_seq(xs), is_sorted_le(xs.view(), i as Nat, j as Nat), slice_view_index]);

/// Swapping two in-range indices of `xs.view()` yields a permutation of `xs.view()`.
pub law slice_swap_is_perm<T: Eq>(xs: &[T], a: usize, b: usize)
    requires a < xs.len() && b < xs.len()
    ensures is_perm(xs.view().swap(a as Nat, b as Nat), xs.view())
    by perm_swap(xs.view(), a as Nat, b as Nat);
