//! Raw pointers `*const T` and `*mut T` with explicit linear `PointsTo<T>` token permissions (`lang/ptr.tl`).
//! Address arithmetic (`addr`, `add`, casts) takes no token; memory accesses put the `ghost` token first
//! after the receiver with zero `unsafe` blocks.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::fnops::FnOnce;
use crate::marker::{Discard, Sized};
use crate::ordering::Ordering;
use crate::tok::PointsTo;

#[prim("ptr.load")] fn prim_load<T: ?Discard>(p: *const T, ghost cell: &mut PointsTo<T>) -> (v: T)
    requires cell.addr() == p.addr() && cell.is_init()
    ensures v == old(cell).value() && cell.addr() == old(cell).addr() && !cell.is_init();
#[prim("ptr.store")] fn prim_store<T: ?Discard>(p: *mut T, ghost cell: &mut PointsTo<T>, v: T)
    requires cell.addr() == p.addr() && !cell.is_init()
    ensures cell.addr() == old(cell).addr() && cell.is_init() && cell.value() == v;

/// Null `*const T` pointer at address `0`.
pub fn null<T>() -> (p: *const T) ensures p.addr() == 0usize { todo() }
/// Null `*mut T` pointer at address `0`.
pub fn null_mut<T>() -> (p: *mut T) ensures p.addr() == 0usize { todo() }
/// Non-null, well-aligned `*const T` pointer with zero provenance (suitable for empty slices/collections).
pub fn dangling<T>() -> (p: *const T) ensures p.addr() != 0usize { todo() }
/// Non-null, well-aligned `*mut T` pointer with zero provenance (`Vec::new`, `HashMap::new`).
pub fn dangling_mut<T>() -> (p: *mut T) ensures p.addr() != 0usize { todo() }

impl<T: ?Sized> *const T {
    /// Numeric virtual address of `self` (`0..2^64`, prim `"ptr.addr"`).
    #[prim("ptr.addr")]
    pub fn addr(self) -> (a: usize) ensures a <= usize::MAX;
    /// Whether `self` is the null address `0`.
    pub open(pub) fn is_null(self) -> (z: bool) ensures z <==> (self.addr() == 0usize) { self.addr() == 0usize }
    /// Reinterprets the pointee type as `*const U` at the same address.
    pub fn cast<U>(self) -> (q: *const U) ensures q.addr() == self.addr() { todo() }
    /// Converts `*const T` to `*mut T` at the same address (writes still require `&mut PointsTo<T>`).
    pub fn cast_mut(self) -> (q: *mut T) ensures q.addr() == self.addr() { todo() }
}

impl<T> *const T {
    /// Offsets `self` forward by `count` elements of `T` (address arithmetic only; takes no token, prim `"ptr.add"`).
    #[prim("ptr.add")]
    pub fn add(self, count: usize) -> (q: *const T) ensures count == 0usize ==> (q.addr() == self.addr());
    /// Borrows the initialized value at `self` under shared token witness `cell`.
    pub fn as_ref(self, ghost cell: &PointsTo<T>) -> (r: &T) requires cell.addr() == self.addr() && cell.is_init() ensures *r == cell.value() { todo() }
}

impl<T: Copy> *const T {
    /// Copies out the initialized `T: Copy` value at `self` without consuming `cell`.
    pub fn read(self, ghost cell: &PointsTo<T>) -> (v: T) requires cell.addr() == self.addr() && cell.is_init() ensures v == cell.value() {
        self.as_ref(ghost cell).copy()
    }
}

impl<T: ?Sized> *mut T {
    /// Numeric virtual address of `self` (`0..2^64`).
    pub open(pub) fn addr(self) -> (a: usize) ensures a == self.cast_const().addr() { self.cast_const().addr() }
    /// Whether `self` is the null address `0`.
    pub open(pub) fn is_null(self) -> (z: bool) ensures z <==> (self.addr() == 0usize) { self.addr() == 0usize }
    /// Converts `*mut T` to `*const T` at the same address.
    pub fn cast_const(self) -> (q: *const T) ensures q.addr() == self.addr() { todo() }
    /// Reinterprets the pointee type as `*mut U` at the same address.
    pub fn cast<U>(self) -> (q: *mut U) ensures q.addr() == self.addr() { todo() }
}

impl<T> *mut T {
    /// Offsets `self` forward by `count` elements of `T` (address arithmetic only; takes no token).
    pub fn add(self, count: usize) -> (q: *mut T) ensures q.addr() == self.cast_const().add(count).addr() {
        self.cast_const().add(count).cast_mut()
    }
    /// Borrows the initialized value at `self` under shared token witness `cell`.
    pub fn as_ref(self, ghost cell: &PointsTo<T>) -> (r: &T) requires cell.addr() == self.addr() && cell.is_init() ensures *r == cell.value() {
        self.cast_const().as_ref(ghost cell)
    }
    /// Moves an initialized value (non-`Copy` or linear `T: ?Discard` included) out of `self`, leaving `cell` uninitialized.
    pub fn take(self, ghost cell: &mut PointsTo<T>) -> (v: T)
        requires cell.addr() == self.addr() && cell.is_init()
        ensures v == old(cell).value() && cell.addr() == old(cell).addr() && !cell.is_init()
    { prim_load(self.cast_const(), ghost cell) }
    /// Writes `x` into `self` without reading or dropping any prior bytes, leaving `cell` initialized to `x`.
    pub fn write(self, ghost cell: &mut PointsTo<T>, x: T)
        requires cell.addr() == self.addr()
        ensures cell.addr() == old(cell).addr() && cell.is_init() && cell.value() == x
    { todo() }
    /// Replaces the initialized value at `self` with `x` and returns the previous value.
    pub fn replace(self, ghost cell: &mut PointsTo<T>, x: T) -> (prev: T)
        requires cell.addr() == self.addr() && cell.is_init()
        ensures prev == old(cell).value() && cell.addr() == old(cell).addr() && cell.is_init() && cell.value() == x
    { let prev: T = prim_load(self.cast_const(), ghost cell); prim_store(self, ghost cell, x); prev }
    /// Runs `f` with an in-place `&mut T` borrow of the initialized cell at `self`.
    pub fn with_mut<R, effect E, F: FnOnce(&mut T) -> R with E>(self, ghost cell: &mut PointsTo<T>, f: F) -> (r: R) with E
        requires cell.addr() == self.addr() && cell.is_init() && f.requires(cell.value())
        ensures cell.addr() == old(cell).addr() && cell.is_init() && f.ensures(old(cell).value(), cell.value(), r)
        exits cell.addr() == old(cell).addr() && cell.is_init() && f.exits(old(cell).value(), cell.value())
    { todo() }
}

impl<T: Copy> *mut T {
    /// Copies out the initialized `T: Copy` value at `self` without mutating `cell`.
    pub fn read(self, ghost cell: &PointsTo<T>) -> (v: T) requires cell.addr() == self.addr() && cell.is_init() ensures v == cell.value() {
        self.cast_const().read(ghost cell)
    }
}

impl<T: ?Sized> Copy for *const T { open(pub) fn copy(&self) -> (r: *const T) ensures r == *self { *self } }
impl<T: ?Sized> Eq for *const T { open(pub) fn eq(&self, other: &*const T) -> (eq: bool) ensures eq <==> ((*self).addr() == (*other).addr()) { (*self).addr() == (*other).addr() } law eq_spec(a, b) by crush([Self::eq]); }
impl<T: ?Sized> Ord for *const T { open(pub) fn cmp(&self, other: &*const T) -> Ordering { (*self).addr().cmp(&(*other).addr()) } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl<T: ?Sized> Copy for *mut T { open(pub) fn copy(&self) -> (r: *mut T) ensures r == *self { *self } }
impl<T: ?Sized> Eq for *mut T { open(pub) fn eq(&self, other: &*mut T) -> (eq: bool) ensures eq <==> ((*self).addr() == (*other).addr()) { (*self).addr() == (*other).addr() } law eq_spec(a, b) by crush([Self::eq]); }
impl<T: ?Sized> Ord for *mut T { open(pub) fn cmp(&self, other: &*mut T) -> Ordering { (*self).addr().cmp(&(*other).addr()) } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
