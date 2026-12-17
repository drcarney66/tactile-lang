//! Unsized slice `[T]`, shared `&[T]`, and second-class `&mut [T]` primitives (`lang/slice.tl`).
//! Binds all 7 `slice.*` primitives (`slice.len`, `slice.index_chk`, `slice.update_chk`,
//! `slice.sub_slice_chk`, `slice.get_unchecked`, `slice.update_unchecked`, `slice.sub_slice_unchecked`),
//! plus `Index`/`IndexMut` for element and range slicing.

use crate::cmp::{Eq, Ord};
use crate::fnops::FnOnce;
use crate::ops::{Index, IndexMut};
use crate::option::Option;
use crate::ordering::Ordering;
use crate::range::{Range, RangeFrom, RangeFull, RangeTo};

#[prim("slice.index_chk")] fn prim_index_chk<T>(xs: &[T], i: usize) -> (r: &T) requires i < xs.len() ensures *r == xs[i];
#[prim("slice.update_chk")] fn prim_update_chk<T>(xs: &mut [T], i: usize, v: T) with T::Drop requires i < xs.len() ensures xs.len() == old(xs).len() && xs[i] == v && forall j in 0usize..xs.len() { j != i ==> (xs[j] == old(xs)[j]) };

impl<T> [T] {
    /// Number of elements in `self` (`List.length`, prim `"slice.len"`).
    #[prim("slice.len")]
    pub fn len(&self) -> usize;

    /// Whether `self` contains zero elements.
    pub open(pub) fn is_empty(&self) -> (empty: bool) ensures empty <==> (self.len() == 0usize) { self.len() == 0usize }

    /// Checked sub-slice `&self[lo..hi]` (`List.extract`, prim `"slice.sub_slice_chk"`).
    #[prim("slice.sub_slice_chk")]
    pub fn sub_slice(&self, lo: usize, hi: usize) -> (s: &[T])
        requires lo <= hi && hi <= self.len()
        ensures s.len() == (hi - lo) && forall i in 0usize..(hi - lo) { s[i] == self[lo + i] };

    /// Explicit unchecked element read (`List.getD`, prim `"slice.get_unchecked"`, `GetUnchecked`).
    #[prim("slice.get_unchecked")]
    pub fn get_unchecked(&self, i: usize) -> (r: &T) requires i < self.len() ensures *r == self[i];

    /// Explicit unchecked element update (`List.set`, prim `"slice.update_unchecked"`, `UpdateUnchecked`).
    #[prim("slice.update_unchecked")]
    pub fn update_unchecked(&mut self, i: usize, v: T) with T::Drop
        requires i < self.len()
        ensures self.len() == old(self).len() && self[i] == v && forall j in 0usize..self.len() { j != i ==> (self[j] == old(self)[j]) };

    /// Explicit unchecked sub-slice (`List.extract`, prim `"slice.sub_slice_unchecked"`, `SubSliceUnchecked`).
    #[prim("slice.sub_slice_unchecked")]
    pub fn sub_slice_unchecked(&self, lo: usize, hi: usize) -> (s: &[T])
        requires lo <= hi && hi <= self.len()
        ensures s.len() == (hi - lo) && forall i in 0usize..(hi - lo) { s[i] == self[lo + i] };

    /// Returns `Some(&self[i])` when `i < self.len()`, or `None` when out of bounds.
    pub fn get(&self, i: usize) -> (r: Option<&T>)
        ensures match r { Option::Some(v) => i < self.len() && *v == self[i], Option::None => i >= self.len() }
    {
        if i < self.len() { Option::Some(prim_index_chk(self, i)) } else { Option::None }
    }
}

impl<T: Eq> Eq for [T] {
    open(pub) fn eq(&self, other: &[T]) -> (eq: bool)
        ensures eq <==> (self.len() == other.len() && forall i in 0usize..self.len() { self[i] == other[i] })
    {
        if self.len() != other.len() { return false; }
        for i in 0usize..self.len() invariant self.len() == other.len() && forall j in 0usize..i { self[j] == other[j] } {
            if self[i] != other[i] { return false; }
        }
        true
    }
    law eq_spec(a, b) by crush([Self::eq, T::eq_spec]);
}
impl<T: Ord> Ord for [T] {
    open(pub) fn cmp(&self, other: &[T]) -> Ordering {
        let n: usize = if self.len() <= other.len() { self.len() } else { other.len() };
        for i in 0usize..n invariant n <= self.len() && n <= other.len() && forall j in 0usize..i { self[j] == other[j] } {
            let ord: Ordering = self[i].cmp(&other[i]);
            if ord != Ordering::Equal { return ord; }
        }
        self.len().cmp(&other.len())
    }
    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq]);
    law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Self::cmp, T::cmp_trans]);
}

impl<T> Index<usize> for [T] {
    type Output = T;
    open(pub) fn index_ok(&self, idx: usize) -> (ok: bool) ensures ok <==> (idx < self.len()) { idx < self.len() }
    fn index(&self, idx: usize) -> (r: &T) ensures *r == self[idx] { prim_index_chk(self, idx) }
}
impl<T> IndexMut<usize> for [T] {
    fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, idx: usize, f: F) -> (r: R) with E
        ensures self.len() == old(self).len() && forall j in 0usize..self.len() { j != idx ==> (self[j] == old(self)[j]) }
        exits self.len() == old(self).len() && forall j in 0usize..self.len() { j != idx ==> (self[j] == old(self)[j]) }
    { todo() }
}
impl<T> Index<Range<usize>> for [T] {
    type Output = [T];
    open(pub) fn index_ok(&self, r: Range<usize>) -> (ok: bool) ensures ok <==> (r.start <= r.end && r.end <= self.len()) { r.start <= r.end && r.end <= self.len() }
    fn index(&self, r: Range<usize>) -> (s: &[T]) ensures s.len() == (r.end - r.start) { self.sub_slice(r.start, r.end) }
}
impl<T> IndexMut<Range<usize>> for [T] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(&mut self, r: Range<usize>, f: F) -> (out: R) with E
        ensures self.len() == old(self).len() && forall j in 0usize..r.start { self[j] == old(self)[j] } && forall j in r.end..self.len() { self[j] == old(self)[j] }
        exits self.len() == old(self).len() && forall j in 0usize..r.start { self[j] == old(self)[j] } && forall j in r.end..self.len() { self[j] == old(self)[j] }
    { todo() }
}
impl<T> Index<RangeFrom<usize>> for [T] {
    type Output = [T];
    open(pub) fn index_ok(&self, r: RangeFrom<usize>) -> (ok: bool) ensures ok <==> (r.start <= self.len()) { r.start <= self.len() }
    fn index(&self, r: RangeFrom<usize>) -> (s: &[T]) ensures s.len() == (self.len() - r.start) { self.sub_slice(r.start, self.len()) }
}
impl<T> Index<RangeTo<usize>> for [T] {
    type Output = [T];
    open(pub) fn index_ok(&self, r: RangeTo<usize>) -> (ok: bool) ensures ok <==> (r.end <= self.len()) { r.end <= self.len() }
    fn index(&self, r: RangeTo<usize>) -> (s: &[T]) ensures s.len() == r.end { self.sub_slice(0usize, r.end) }
}
impl<T> Index<RangeFull> for [T] {
    type Output = [T];
    fn index(&self, _r: RangeFull) -> (s: &[T]) ensures s.len() == self.len() { self }
}
