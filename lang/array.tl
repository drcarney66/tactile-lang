//! Fixed-size value arrays `[T; N]` and the `array::splat` / `array::copy` Core loops (`lang/array.tl`).
//! Binds prim `"array.len"`, `"array.index_chk"`, `"array.update_chk"`, `"array.splat"` and lang keys
//! `"array_splat"` and `"array_copy"`.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::fnops::FnOnce;
use crate::ops::{Index, IndexMut};
use crate::ordering::Ordering;

/// Maximum fixed-array length lowered directly to Core `ArrSplat(n)` without a loop.
pub const MAX_INLINE_SPLAT: usize = 16usize;

#[prim("array.index_chk")] fn prim_index_chk<T, const N: usize>(xs: &[T; N], i: usize) -> (r: &T) requires i < N ensures *r == xs[i];
#[prim("array.update_chk")] fn prim_update_chk<T, const N: usize>(xs: [T; N], i: usize, v: T) -> (ys: [T; N]) with T::Drop requires i < N ensures ys[i] == v && forall j in 0usize..N { j != i ==> (ys[j] == xs[j]) };
#[prim("array.splat")] fn prim_splat<T: Copy, const N: usize>(v: T) -> (xs: [T; N]) requires N <= MAX_INLINE_SPLAT ensures forall i in 0usize..N { xs[i] == v };

/// Constructs `[v; N]`, using inline `ArrSplat` up to `MAX_INLINE_SPLAT` and a Core loop above it (`#[lang("array_splat")]`).
#[lang("array_splat")]
pub fn splat<T: Copy, const N: usize>(v: T) -> (xs: [T; N])
    ensures forall i in 0usize..N { xs[i] == v }
{
    if N <= MAX_INLINE_SPLAT { prim_splat::<T, N>(v) } else { todo() }
}

/// Duplicates `src` element by element via a Core loop (`#[lang("array_copy")]`).
#[lang("array_copy")]
pub fn copy<T: Copy, const N: usize>(src: &[T; N]) -> (dst: [T; N])
    ensures forall i in 0usize..N { dst[i] == src[i] }
{
    if N == 0usize { return todo(); }
    let mut dst: [T; N] = splat::<T, N>(src[0usize].copy());
    for i in 1usize..N invariant forall j in 0usize..i { dst[j] == src[j] } {
        dst = prim_update_chk(dst, i, src[i].copy());
    }
    dst
}

impl<T, const N: usize> [T; N] {
    /// Compile-time element count `N` of `self` (`List.length`, prim `"array.len"`).
    #[prim("array.len")]
    pub fn len(&self) -> (n: usize) ensures n == N;
    /// Whether `N == 0`.
    pub open(pub) fn is_empty(&self) -> (empty: bool) ensures empty <==> (N == 0usize) { N == 0usize }
    /// Borrows `self` as a shared slice `&[T]` of length `N`.
    pub fn as_slice(&self) -> (s: &[T]) ensures s.len() == N && forall i in 0usize..N { s[i] == self[i] } { todo() }
}

impl<T: Copy, const N: usize> Copy for [T; N] {
    fn copy(&self) -> (r: [T; N]) ensures forall i in 0usize..N { r[i] == self[i] } { copy(self) }
}
impl<T: Eq, const N: usize> Eq for [T; N] {
    open(pub) fn eq(&self, other: &[T; N]) -> (eq: bool) ensures eq <==> forall i in 0usize..N { self[i] == other[i] } {
        for i in 0usize..N invariant forall j in 0usize..i { self[j] == other[j] } {
            if self[i] != other[i] { return false; }
        }
        true
    }
    law eq_spec(a, b) by crush([Self::eq, T::eq_spec]);
}
impl<T: Ord, const N: usize> Ord for [T; N] {
    open(pub) fn cmp(&self, other: &[T; N]) -> Ordering {
        for i in 0usize..N invariant forall j in 0usize..i { self[j] == other[j] } {
            let ord: Ordering = self[i].cmp(&other[i]);
            if ord != Ordering::Equal { return ord; }
        }
        Ordering::Equal
    }
    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq]);
    law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Self::cmp, T::cmp_trans]);
}
impl<T, const N: usize> Index<usize> for [T; N] {
    type Output = T;
    open(pub) fn index_ok(&self, i: usize) -> (ok: bool) ensures ok <==> (i < N) { i < N }
    fn index(&self, i: usize) -> (r: &T) ensures *r == self[i] { prim_index_chk(self, i) }
}
impl<T, const N: usize> IndexMut<usize> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, idx: usize, f: F) -> (r: R) with E
        ensures forall j in 0usize..N { j != idx ==> (self[j] == old(self)[j]) }
        exits forall j in 0usize..N { j != idx ==> (self[j] == old(self)[j]) }
    {
        todo()
    }
}
