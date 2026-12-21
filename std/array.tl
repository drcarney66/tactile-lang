//! Fixed-size array helpers, `View` impl, `from_fn`, `map`, range indexing, and iteration (`std/array.tl`).
//!
//! Re-exports `lang::array::{MAX_INLINE_SPLAT, splat, copy}` (Core loops)
//! and adds `impl<T, const N: usize> View for [T; N]`, `from_fn`,
//! `try_from_fn`, `from_ref`, inherent `[T; N]::map`, `each_ref`, `iter`, `update_slice`,
//! range `Index`/`IndexMut` impls, `ArrayIntoIter<T, N>`, and array view/copy laws.

use crate::cmp::View;
use crate::iter::{DoubleEndedIterator, ExactSizeIterator, IntoIter, Iterator};
use crate::ptr::drop_prefix;
use crate::slice::{SliceIter, slice_ref_seq};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fnops::{FnMut, FnOnce};
use lang::ghost_num::Nat;
use lang::int::usize;
use lang::ops::{Index, IndexMut};
use lang::option::Option;
use lang::range::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use lang::result::Result;
use lang::seq::Seq;
use lang::tok::PointsToArray;
use tactics_api::attrs::simp;

pub use lang::array::{MAX_INLINE_SPLAT, copy, splat};

// ---- `impl View for [T; N]` -------------------------------------------------------------------------

impl<T, const N: usize> View for [T; N] {
    ghost type V = Seq<T>;

    open(pub) ghost fn view(&self) -> (s: Seq<T>)
        ensures s.len() == (N as Nat)
        ensures forall i in 0usize..N { s.index_at(i as Nat) == self[i] }
    {
        Seq::from_prefix::<N>(self, N)
    }
}

// ---- Stack array slot primitives and drop-on-abort guard --------------------------------------------

/// Kernel specification for allocating `N` uninitialized stack cells of `T`.
#[kernel("Array.stackUninit")]
pub ghost fn kernel_stack_uninit_array<T, const N: usize>() -> (*mut T, PointsToArray<T>);

/// Cross-crate transparent specification for `stack_uninit_array`.
pub open(pub) ghost fn stack_uninit_array_def<T, const N: usize>() -> (*mut T, PointsToArray<T>) {
    kernel_stack_uninit_array::<T, N>()
}

#[ext_op(stack_uninit_array_def)]
fn stack_uninit_array<T, const N: usize>() -> (ptr: *mut T, ghost cells: PointsToArray<T>)
    ensures (ptr, cells) == stack_uninit_array_def::<T, N>()
    ensures cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen()
    ensures cells.init_prefix(0usize);

/// Kernel specification for finalizing `N` initialized stack cells into `[T; N]`.
#[kernel("Array.stackAssumeInit")]
pub ghost fn kernel_stack_assume_init_array<T, const N: usize>(ptr: *mut T, cells: PointsToArray<T>) -> [T; N]
    requires cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen() && cells.init_prefix(N);

/// Cross-crate transparent specification for `stack_assume_init_array`.
pub open(pub) ghost fn stack_assume_init_array_def<T, const N: usize>(
    ptr: *mut T,
    cells: PointsToArray<T>,
) -> [T; N]
    requires cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen() && cells.init_prefix(N)
{
    kernel_stack_assume_init_array::<T, N>(ptr, cells)
}

#[ext_op(stack_assume_init_array_def)]
fn stack_assume_init_array<T, const N: usize>(ptr: *mut T, ghost cells: PointsToArray<T>) -> (xs: [T; N])
    requires cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen() && cells.init_prefix(N)
    ensures xs == stack_assume_init_array_def::<T, N>(ptr, cells)
    ensures forall i in 0usize..N { xs[i] == cells.value(i) };

/// Kernel specification for releasing an uninitialized `N`-slot stack array token.
#[kernel("Array.stackFreeUninit")]
pub ghost fn kernel_stack_free_uninit_array<T, const N: usize>(ptr: *mut T, cells: PointsToArray<T>)
    requires cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen() && cells.init_prefix(0usize);

/// Cross-crate transparent specification for `stack_free_uninit_array`.
pub open(pub) ghost fn stack_free_uninit_array_def<T, const N: usize>(ptr: *mut T, cells: PointsToArray<T>)
    requires cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen() && cells.init_prefix(0usize)
{
    kernel_stack_free_uninit_array::<T, N>(ptr, cells);
}

#[ext_op(stack_free_uninit_array_def)]
fn stack_free_uninit_array<T, const N: usize>(ptr: *mut T, ghost cells: PointsToArray<T>)
    requires cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen() && cells.init_prefix(0usize)
    ensures stack_free_uninit_array_def::<T, N>(ptr, cells) == ();

/// Kernel specification for exposing an owned `[T; N]` as `N` initialized stack cells.
#[kernel("Array.stackIntoRaw")]
pub ghost fn kernel_stack_into_raw_array<T, const N: usize>(xs: [T; N]) -> (*mut T, PointsToArray<T>);

/// Cross-crate transparent specification for `stack_into_raw_array`.
pub open(pub) ghost fn stack_into_raw_array_def<T, const N: usize>(xs: [T; N]) -> (*mut T, PointsToArray<T>) {
    kernel_stack_into_raw_array::<T, N>(xs)
}

#[ext_op(stack_into_raw_array_def)]
fn stack_into_raw_array<T, const N: usize>(xs: [T; N]) -> (ptr: *mut T, ghost cells: PointsToArray<T>)
    ensures (ptr, cells) == stack_into_raw_array_def::<T, N>(xs)
    ensures cells.base() == ptr.addr() && cells.count() == N && !cells.is_frozen()
    ensures cells.init_prefix(N) && forall i in 0usize..N { cells.value(i) == xs[i] };

/// Kernel specification for viewing `&T` as a length-1 array reference `&[T; 1]`.
#[kernel("Array.fromRef")]
pub ghost fn kernel_array_from_ref<T>(s: &T) -> (a: &[T; 1usize])
    ensures a[0usize] == *s;

/// Cross-crate transparent specification for `array::from_ref`.
pub open(pub) ghost fn array_from_ref_def<T>(s: &T) -> (a: &[T; 1usize])
    ensures a[0usize] == *s
{
    kernel_array_from_ref::<T>(s)
}

/// Kernel specification for closure-scoped mutable slice view of `[T; N]`.
#[kernel("Array.updateSlice")]
pub ghost fn kernel_array_update_slice<T, const N: usize, R, effect E, F: FnOnce(&mut [T]) -> R with E>(
    xs: [T; N],
    f: F,
) -> ([T; N], R);

/// Cross-crate transparent specification for `[T; N]::update_slice`.
pub open(pub) ghost fn array_update_slice_def<T, const N: usize, R, effect E, F: FnOnce(&mut [T]) -> R with E>(
    xs: [T; N],
    f: F,
) -> ([T; N], R) {
    kernel_array_update_slice::<T, N, R, E, F>(xs, f)
}

#[ext_op(array_update_slice_def)]
fn prim_array_update_slice<T, const N: usize, R, effect E, F: FnOnce(&mut [T]) -> R with E>(
    xs: &mut [T; N],
    f: F,
) -> (out: R) with E
    requires f.requires(xs.view())
    ensures (*xs, out) == array_update_slice_def::<T, N, R, E, F>(*old(xs), f)
    ensures f.ensures(old(xs).view(), xs.view(), out)
    exits f.exits(old(xs).view(), xs.view());

/// Linear guard owning a partially initialized `[T; N]` stack buffer, dropping `0..init` on `Err`
/// or `ctl` abort exit and disarmed by move destructuring once all `N` elements are initialized.
struct ArrayInitGuard<T, const N: usize> {
    ptr: *mut T,
    init: usize,
    ghost cells: PointsToArray<T>,
} invariant {
    self.cells.base() == self.ptr.addr()
        && self.cells.count() == N
        && !self.cells.is_frozen()
        && self.init <= N
        && self.cells.init_prefix(self.init)
}

impl<T, const N: usize> Drop for ArrayInitGuard<T, N> {
    effect E = T::Drop;

    fn drop(self) with T::Drop {
        let ArrayInitGuard { ptr, init, ghost mut cells } = self;
        drop_prefix(ptr, ghost &mut cells, init);
        stack_free_uninit_array::<T, N>(ptr, ghost cells);
    }
}

// ---- Free array constructors (`from_fn`, `try_from_fn`, `from_ref`) ---------------------------------

/// Constructs `[T; N]` by calling `cb(i)` for `i = 0..N` in order (drops partially built elements
/// on a `ctl` abort exit, so the row carries `E + T::Drop + F::Drop`).
pub fn from_fn<T, const N: usize, effect E, F: FnMut(usize) -> T with E>(
    mut cb: F,
) -> (xs: [T; N]) with E + T::Drop + F::Drop
    requires forall i in 0usize..N { cb.requires(i) }
    ensures forall i in 0usize..N { cb.ensures(i, xs[i]) }
    exits exists i in 0usize..N { cb.exits(i) }
{
    let (ptr, ghost cells) = stack_uninit_array::<T, N>();
    let mut guard = ArrayInitGuard::<T, N> { ptr, init: 0usize, ghost cells };
    while guard.init < N
        invariant guard.init <= N
        invariant guard.cells.base() == guard.ptr.addr() && guard.cells.count() == N && !guard.cells.is_frozen()
        invariant guard.cells.init_prefix(guard.init)
        invariant forall j in 0usize..guard.init { cb.ensures(j, guard.cells.value(j)) }
        decreases N - guard.init
    {
        let v = cb(guard.init);
        guard.ptr.write_at(ghost &mut guard.cells, guard.init, v);
        guard.init += 1usize;
    }
    let ArrayInitGuard { ptr: out_ptr, init: _, ghost cells: out_cells } = guard;
    stack_assume_init_array::<T, N>(out_ptr, ghost out_cells)
}

/// Fallibly constructs `[T; N]` by calling `cb(i)` for `i = 0..N`, short-circuiting on the first `Err`
/// and dropping any already-constructed elements.
pub fn try_from_fn<T, Err, const N: usize, effect E, F: FnMut(usize) -> Result<T, Err> with E>(
    mut cb: F,
) -> (r: Result<[T; N], Err>) with E + T::Drop + F::Drop
    requires forall i in 0usize..N { cb.requires(i) }
    ensures match r {
        Result::Ok(xs) => forall i in 0usize..N { cb.ensures(i, Result::Ok(xs[i])) },
        Result::Err(e) => exists i in 0usize..N { cb.ensures(i, Result::Err(e)) },
    }
    exits exists i in 0usize..N { cb.exits(i) }
{
    let (ptr, ghost cells) = stack_uninit_array::<T, N>();
    let mut guard = ArrayInitGuard::<T, N> { ptr, init: 0usize, ghost cells };
    while guard.init < N
        invariant guard.init <= N
        invariant guard.cells.base() == guard.ptr.addr() && guard.cells.count() == N && !guard.cells.is_frozen()
        invariant guard.cells.init_prefix(guard.init)
        invariant forall j in 0usize..guard.init { cb.ensures(j, Result::Ok(guard.cells.value(j))) }
        decreases N - guard.init
    {
        match cb(guard.init) {
            Result::Ok(v) => {
                guard.ptr.write_at(ghost &mut guard.cells, guard.init, v);
                guard.init += 1usize;
            }
            Result::Err(e) => {
                return Result::Err(e);
            }
        }
    }
    let ArrayInitGuard { ptr: out_ptr, init: _, ghost cells: out_cells } = guard;
    Result::Ok(stack_assume_init_array::<T, N>(out_ptr, ghost out_cells))
}

/// Converts a shared reference `&T` into a length-1 array reference `&[T; 1]`.
#[ext_op(array_from_ref_def)]
pub fn from_ref<T>(s: &T) -> (a: &[T; 1usize])
    ensures a == array_from_ref_def::<T>(s)
    ensures a[0usize] == *s;

// ---- Inherent `[T; N]` helpers ----------------------------------------------------------------------

impl<T, const N: usize> [T; N] {
    /// Maps every element of `self` by value through `f` in index order `0..N`, producing `[U; N]`.
    pub fn map<U, effect E, F: FnMut(T) -> U with E>(
        self,
        mut f: F,
    ) -> (ys: [U; N]) with E + T::Drop + U::Drop + F::Drop
        requires forall i in 0usize..N { f.requires(self[i]) }
        ensures forall i in 0usize..N { f.ensures(self[i], ys[i]) }
        exits exists i in 0usize..N { f.exits(self[i]) }
    {
        let ghost orig = self.view();
        let mut it = ArrayIntoIter::new(self);
        let (ptr, ghost cells) = stack_uninit_array::<U, N>();
        let mut guard = ArrayInitGuard::<U, N> { ptr, init: 0usize, ghost cells };
        while guard.init < N
            invariant guard.init <= N
            invariant guard.cells.base() == guard.ptr.addr()
                && guard.cells.count() == N
                && !guard.cells.is_frozen()
            invariant guard.cells.init_prefix(guard.init)
            invariant it.remaining() == orig.subrange(guard.init as Nat, N as Nat)
            invariant forall j in 0usize..guard.init {
                f.ensures(orig.index_at(j as Nat), guard.cells.value(j))
            }
            decreases N - guard.init
        {
            let x = ArrayIntoIter::next(&mut it).unwrap();
            let y = f(x);
            guard.ptr.write_at(ghost &mut guard.cells, guard.init, y);
            guard.init += 1usize;
        }
        let ArrayInitGuard { ptr: out_ptr, init: _, ghost cells: out_cells } = guard;
        stack_assume_init_array::<U, N>(out_ptr, ghost out_cells)
    }

    /// Borrows each element of `self` into an array of shared references `[&T; N]`.
    pub fn each_ref(&self) -> (refs: [&T; N])
        ensures forall i in 0usize..N { *refs[i] == self[i] }
    {
        from_fn::<&T, N, (), _>(|i| &self[i])
    }

    /// Returns a pure iterator yielding `&T` references over `0..N`.
    pub fn iter(&self) -> (it: SliceIter<T>)
        ensures it.seen() == Seq::empty()
        ensures it.remaining() == slice_ref_seq(self.as_slice(), 0usize, N)
    {
        SliceIter::new(self.as_slice())
    }

    /// Closure-scoped mutable slice view of `&mut self` (replaces returning `&mut [T]`).
    pub fn update_slice<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        f: F,
    ) -> (out: R) with E
        requires f.requires(self.view())
        ensures f.ensures(old(self).view(), self.view(), out)
        exits f.exits(old(self).view(), self.view())
    {
        prim_array_update_slice::<T, N, R, E, F>(self, f)
    }
}

// ---- Range `Index` and `IndexMut` impls on `[T; N]` -------------------------------------------------

impl<T, const N: usize> Index<Range<usize>> for [T; N] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: Range<usize>) -> (ok: bool)
        ensures ok <==> (r.start <= r.end && r.end <= N)
    {
        r.start <= r.end && r.end <= N
    }

    fn index(&self, r: Range<usize>) -> (s: &[T])
        ensures s.len() == r.end - r.start
        ensures s.view() == self.view().subrange(r.start as Nat, r.end as Nat)
    {
        self.as_slice().sub_slice(r.start, r.end)
    }
}

impl<T, const N: usize> IndexMut<Range<usize>> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: Range<usize>,
        f: F,
    ) -> (out: R) with E
        ensures forall j in 0usize..r.start { self[j] == old(self)[j] }
        ensures forall j in r.end..N { self[j] == old(self)[j] }
        exits forall j in 0usize..r.start { self[j] == old(self)[j] }
        exits forall j in r.end..N { self[j] == old(self)[j] }
    {
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T, const N: usize> Index<RangeInclusive<usize>> for [T; N] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeInclusive<usize>) -> (ok: bool)
        ensures ok <==> (!r.is_exhausted() && *r.start() <= *r.end() && *r.end() < N)
    {
        !r.is_exhausted() && *r.start() <= *r.end() && *r.end() < N
    }

    fn index(&self, r: RangeInclusive<usize>) -> (s: &[T])
        ensures s.len() == (*r.end() - *r.start()) + 1usize
        ensures s.view() == self.view().subrange(*r.start() as Nat, (*r.end() as Nat) + 1)
    {
        self.as_slice().sub_slice(*r.start(), *r.end() + 1usize)
    }
}

impl<T, const N: usize> IndexMut<RangeInclusive<usize>> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeInclusive<usize>,
        f: F,
    ) -> (out: R) with E
        ensures forall j in 0usize..(*r.start()) { self[j] == old(self)[j] }
        ensures forall j in (*r.end() + 1usize)..N { self[j] == old(self)[j] }
        exits forall j in 0usize..(*r.start()) { self[j] == old(self)[j] }
        exits forall j in (*r.end() + 1usize)..N { self[j] == old(self)[j] }
    {
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T, const N: usize> Index<RangeFrom<usize>> for [T; N] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeFrom<usize>) -> (ok: bool)
        ensures ok <==> (r.start <= N)
    {
        r.start <= N
    }

    fn index(&self, r: RangeFrom<usize>) -> (s: &[T])
        ensures s.len() == N - r.start
        ensures s.view() == self.view().subrange(r.start as Nat, N as Nat)
    {
        self.as_slice().sub_slice(r.start, N)
    }
}

impl<T, const N: usize> IndexMut<RangeFrom<usize>> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeFrom<usize>,
        f: F,
    ) -> (out: R) with E
        ensures forall j in 0usize..r.start { self[j] == old(self)[j] }
        exits forall j in 0usize..r.start { self[j] == old(self)[j] }
    {
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T, const N: usize> Index<RangeTo<usize>> for [T; N] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeTo<usize>) -> (ok: bool)
        ensures ok <==> (r.end <= N)
    {
        r.end <= N
    }

    fn index(&self, r: RangeTo<usize>) -> (s: &[T])
        ensures s.len() == r.end
        ensures s.view() == self.view().subrange(0, r.end as Nat)
    {
        self.as_slice().sub_slice(0usize, r.end)
    }
}

impl<T, const N: usize> IndexMut<RangeTo<usize>> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeTo<usize>,
        f: F,
    ) -> (out: R) with E
        ensures forall j in r.end..N { self[j] == old(self)[j] }
        exits forall j in r.end..N { self[j] == old(self)[j] }
    {
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T, const N: usize> Index<RangeToInclusive<usize>> for [T; N] {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeToInclusive<usize>) -> (ok: bool)
        ensures ok <==> (r.end < N)
    {
        r.end < N
    }

    fn index(&self, r: RangeToInclusive<usize>) -> (s: &[T])
        ensures s.len() == r.end + 1usize
        ensures s.view() == self.view().subrange(0, (r.end as Nat) + 1)
    {
        self.as_slice().sub_slice(0usize, r.end + 1usize)
    }
}

impl<T, const N: usize> IndexMut<RangeToInclusive<usize>> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: RangeToInclusive<usize>,
        f: F,
    ) -> (out: R) with E
        ensures forall j in (r.end + 1usize)..N { self[j] == old(self)[j] }
        exits forall j in (r.end + 1usize)..N { self[j] == old(self)[j] }
    {
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T, const N: usize> Index<RangeFull> for [T; N] {
    type Output = [T];

    fn index(&self, _r: RangeFull) -> (s: &[T])
        ensures s.len() == N && s.view() == self.view()
    {
        self.as_slice()
    }
}

impl<T, const N: usize> IndexMut<RangeFull> for [T; N] {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        _r: RangeFull,
        f: F,
    ) -> (out: R) with E
        ensures true
        exits true
    {
        self.update_slice(f)
    }
}

// ---- By-value and by-reference array iteration ------------------------------------------------------

/// Pure double-ended exact-size by-value iterator consuming a fixed-size array `[T; N]`.
pub struct ArrayIntoIter<T, const N: usize> {
    slots: [Option<T>; N],
    pos: usize,
    end: usize,
    ghost items_all: Seq<T>,
} invariant {
    self.pos <= self.end && self.end <= N && self.items_all.len() == (N as Nat)
        && forall i in 0usize..N {
            (self.pos <= i && i < self.end) ==> self.slots[i] == Option::Some(self.items_all.index_at(i as Nat))
        }
        && forall i in 0usize..N {
            (i < self.pos || i >= self.end) ==> self.slots[i].is_none()
        }
}

impl<T, const N: usize> ArrayIntoIter<T, N> {
    /// Constructs a by-value iterator consuming `data: [T; N]`.
    pub fn new(data: [T; N]) -> (it: ArrayIntoIter<T, N>)
        ensures it.seen() == Seq::empty() && it.remaining() == data.view()
    {
        let ghost items_all = data.view();
        let (src_ptr, ghost mut src_cells) = stack_into_raw_array::<T, N>(data);
        let (dst_ptr, ghost mut dst_cells) = stack_uninit_array::<Option<T>, N>();
        for i in 0usize..N
            invariant src_cells.base() == src_ptr.addr() && src_cells.count() == N && !src_cells.is_frozen()
            invariant dst_cells.base() == dst_ptr.addr() && dst_cells.count() == N && !dst_cells.is_frozen()
            invariant forall j in 0usize..N { src_cells.is_init(j) == (i <= j) }
            invariant forall j in i..N { src_cells.value(j) == items_all.index_at(j as Nat) }
            invariant dst_cells.init_prefix(i)
            invariant forall j in 0usize..i { dst_cells.value(j) == Option::Some(items_all.index_at(j as Nat)) }
        {
            let elem = src_ptr.take_at(ghost &mut src_cells, i);
            dst_ptr.write_at(ghost &mut dst_cells, i, Option::Some(elem));
        }
        stack_free_uninit_array::<T, N>(src_ptr, ghost src_cells);
        let slots = stack_assume_init_array::<Option<T>, N>(dst_ptr, ghost dst_cells);
        ArrayIntoIter { slots, pos: 0usize, end: N, ghost items_all }
    }
}

impl<T, const N: usize> Iterator for ArrayIntoIter<T, N> {
    type Item = T;

    ghost fn seen(&self) -> Seq<T> {
        self.items_all.subrange(0, self.pos as Nat)
    }

    ghost fn remaining(&self) -> Seq<T> {
        self.items_all.subrange(self.pos as Nat, self.end as Nat)
    }

    fn next(&mut self) -> (r: Option<T>) {
        if self.pos == self.end {
            Option::None
        } else {
            let idx = self.pos;
            self.pos += 1usize;
            self.slots[idx].take()
        }
    }
}

impl<T, const N: usize> DoubleEndedIterator for ArrayIntoIter<T, N> {
    fn next_back(&mut self) -> (r: Option<T>) {
        if self.pos == self.end {
            Option::None
        } else {
            self.end -= 1usize;
            self.slots[self.end].take()
        }
    }
}

impl<T, const N: usize> ExactSizeIterator for ArrayIntoIter<T, N> {
    open fn len(&self) -> (n: usize) {
        self.end - self.pos
    }
}

impl<T, const N: usize> IntoIter for [T; N] {
    type Item = T;
    type IntoIter = ArrayIntoIter<T, N>;

    open(pub) ghost fn items(&self) -> Seq<T> {
        self.view()
    }

    fn into_iter(self) -> (it: ArrayIntoIter<T, N>)
        ensures it.seen() == Seq::empty() && it.remaining() == self.view()
    {
        ArrayIntoIter::new(self)
    }
}

impl<T, const N: usize> IntoIter for &[T; N] {
    type Item = &T;
    type IntoIter = SliceIter<T>;

    open(pub) ghost fn items(&self) -> Seq<&T> {
        slice_ref_seq(self.as_slice(), 0usize, N)
    }

    fn into_iter(self) -> (it: SliceIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == self.items()
    {
        SliceIter::new(self.as_slice())
    }
}

// ---- Array view, splat, and copy laws ---------------------------------------------------------------

/// `xs.view().len()` equals `N as Nat`.
#[simp]
pub law array_view_len<T, const N: usize>(xs: [T; N])
    ensures xs.view().len() == (N as Nat)
    by crush([<[T; N] as View>::view, Seq::from_prefix]);

/// Indexing `xs.view()` at `i < N` agrees with `xs[i]`.
#[simp]
pub law array_view_index<T, const N: usize>(xs: [T; N], i: usize)
    requires i < N
    ensures xs.view().index_at(i as Nat) == xs[i]
    by crush([<[T; N] as View>::view, Seq::from_prefix]);

/// Borrowing `[T; N]` as a slice preserves its ghost `Seq<T>` view.
#[simp]
pub law array_view_eq_as_slice<T, const N: usize>(xs: [T; N])
    ensures xs.as_slice().view() == xs.view()
    by crush([Seq::ext, array_view_len, array_view_index, <[T] as View>::view]);

/// `splat::<T, N>(v).view()` equals `Seq::filled(N as Nat, v)`.
#[simp]
pub law array_splat_view<T: Copy, const N: usize>(v: T)
    ensures splat::<T, N>(v).view() == Seq::filled(N as Nat, v)
    by crush([Seq::ext, splat::<T, N>::ensures(v), array_view_len, array_view_index, Seq::filled]);

/// `copy(&xs).view()` equals `xs.view()`.
#[simp]
pub law array_copy_view<T: Copy, const N: usize>(xs: [T; N])
    ensures copy::<T, N>(&xs).view() == xs.view()
    by crush([Seq::ext, copy::<T, N>::ensures(&xs), array_view_len, array_view_index]);

/// `copy(&xs)` equals `xs`.
#[simp]
pub law array_copy_eq<T: Copy, const N: usize>(xs: [T; N])
    ensures copy::<T, N>(&xs) == xs
    by crush([copy::<T, N>::ensures(&xs)]);
