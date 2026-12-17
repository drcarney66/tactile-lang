//! Heap-allocated single-cell owner `Box<T>` over linear `PointsTo<T>` (`std/alloc/box.tl`).
//!
//! Owns one initialized heap cell via `(ptr: *mut T, ghost cell: PointsTo<T>)` with struct
//! invariant `cell.addr() == ptr.addr() && cell.is_init()`, `Deref`/`DerefMut` to `T`, and
//! `Drop` with `effect E = Alloc + T::Drop`.
//!
//! All trait implementations are written by hand (no `#[derive]` inside `std`).

use crate::alloc::alloc::{Alloc, TryAllocCell, alloc_cell, dealloc_cell, try_alloc_cell};
use crate::clone::Clone;
use crate::cmp::View;
use crate::fmt::{Debug, Display, FmtError, Write};
use crate::hash::{Hash, Hasher};
use crate::mem::size_of;
use crate::ptr::drop_in_place;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::deref::{Deref, DerefMut};
use lang::drop::Drop;
use lang::fnops::FnOnce;
use lang::int::usize;
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::tok::PointsTo;
use tactics_api::attrs::simp;

// ---- `Box<T>` definition and `View` -----------------------------------------------------------------

/// Heap-allocated unique owner of one initialized `T`, backed by linear `PointsTo<T>`.
pub struct Box<T> {
    ptr: *mut T,
    ghost cell: PointsTo<T>,
} invariant {
    self.cell.addr() == self.ptr.addr() && self.cell.is_init() && !self.ptr.is_null()
}

impl<T> View for Box<T> {
    ghost type V = T;

    ghost fn view(&self) -> T {
        self.cell.value()
    }
}

// ---- Inherent methods on `Box<T>` -------------------------------------------------------------------

impl<T> Box<T> {
    /// Allocates a single heap cell and initializes it with `x`.
    pub fn new(x: T) -> (b: Box<T>) with Alloc
        ensures b.view() == x
    {
        let (ptr, ghost mut cell) = alloc_cell::<T>();
        ptr.write(ghost &mut cell, x);
        Box { ptr, ghost cell }
    }

    /// Fallible heap allocation returning `Option::None` (dropping `x`) if the allocator refuses.
    pub fn try_new(x: T) -> (r: Option<Box<T>>) with Alloc + T::Drop
        ensures match r {
            Option::Some(b) => b.view() == x,
            Option::None => size_of::<T>() > 0usize,
        }
    {
        match try_alloc_cell::<T>() {
            TryAllocCell::Ok { ptr, ghost mut cell } => {
                ptr.write(ghost &mut cell, x);
                Option::Some(Box { ptr, ghost cell })
            }
            TryAllocCell::Oom => Option::None,
        }
    }

    /// Moves the owned value `T` out of `self` and deallocates the empty cell (no `T::Drop`).
    pub fn into_inner(self) -> (v: T) with Alloc
        ensures v == self.view()
    {
        let Box { ptr, ghost mut cell } = self;
        let v = ptr.take(ghost &mut cell);
        dealloc_cell(ptr, ghost cell);
        v
    }

    /// Raw pointer to the owned heap cell.
    pub fn as_ptr(&self) -> (p: *const T)
        ensures !p.is_null()
    {
        self.ptr.cast_const()
    }

    /// Borrows the heap-allocated value as `&T`.
    pub fn as_ref(&self) -> (r: &T)
        ensures *r == self.view()
    {
        self.ptr.as_ref(ghost &self.cell)
    }

    /// Replaces the boxed value with `x` in place and returns the previous value (pure, no alloc).
    pub fn replace(&mut self, x: T) -> (prev: T)
        ensures prev == old(self).view() && self.view() == x
    {
        self.ptr.replace(ghost &mut self.cell, x)
    }

    /// Runs non-escaping `f` on `&mut T` in place and returns `f`'s exec result `r: R`, preserving
    /// `Box`'s invariant on both normal returns and `ctl` abort exits.
    pub fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, f: F) -> (r: R) with E
        requires f.requires(self.view())
        ensures f.ensures(old(self).view(), self.view(), r)
        exits f.exits(old(self).view(), self.view())
    {
        self.ptr.with_mut(ghost &mut self.cell, f)
    }

    /// Unpacks `self` into its raw pointer and linear `PointsTo<T>` token without deallocating.
    pub fn leak(self) -> (ptr: *mut T, ghost cell: PointsTo<T>)
        ensures cell.addr() == ptr.addr() && cell.is_init() && !ptr.is_null()
        ensures cell.value() == self.view()
    {
        let Box { ptr, ghost cell } = self;
        (ptr, ghost cell)
    }

    /// Reconstructs a `Box<T>` from an initialized raw pointer and its linear `PointsTo<T>` token.
    pub fn from_raw(ptr: *mut T, ghost cell: PointsTo<T>) -> (b: Box<T>)
        requires cell.addr() == ptr.addr() && cell.is_init() && !ptr.is_null()
        ensures b.view() == cell.value()
    {
        Box { ptr, ghost cell }
    }
}

// ---- Standard trait implementations (hand-written; no `#[derive]` inside `std`) ---------------------

impl<T> Drop for Box<T> {
    effect E = Alloc + T::Drop;

    fn drop(self) with Alloc + T::Drop {
        let Box { ptr, ghost mut cell } = self;
        drop_in_place(ptr, ghost &mut cell);
        dealloc_cell(ptr, ghost cell);
    }
}

impl<T> Deref for Box<T> {
    type Target = T;

    fn deref(&self) -> (r: &T)
        ensures *r == self.view()
    {
        self.as_ref()
    }
}

impl<T> DerefMut for Box<T> {
    fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, f: F) -> (r: R) with E {
        Box::update(self, f)
    }
}

impl<T: Clone> Clone for Box<T> {
    effect E = Alloc + T::E;

    fn clone(&self) -> (c: Box<T>) with Alloc + T::E
        ensures c.view() == self.view()
    {
        Box::new(self.as_ref().clone())
    }
}

impl<T: Eq> Eq for Box<T> {
    open fn eq(&self, other: &Box<T>) -> (eq: bool)
        ensures eq <==> (self.view() == other.view())
    {
        self.as_ref().eq(other.as_ref())
    }
    law eq_spec(a, b) by crush([Box::eq, T::eq_spec]);
}

impl<T: Ord> Ord for Box<T> {
    open fn cmp(&self, other: &Box<T>) -> Ordering {
        self.as_ref().cmp(other.as_ref())
    }
    law cmp_eq(a, b) by crush([Box::cmp, T::cmp_eq]);
    law cmp_antisym(a, b) by crush([Box::cmp, T::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Box::cmp, T::cmp_trans]);
}

impl<T: Hash> Hash for Box<T> {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.as_ref().hash(state)
    }
}

impl<T: Display> Display for Box<T> {
    ghost fn display_text(&self) -> Seq<u8> {
        self.view().display_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Display::fmt(self.as_ref(), f)
    }
}

impl<T: Debug> Debug for Box<T> {
    ghost fn debug_text(&self) -> Seq<u8> {
        self.view().debug_text()
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        Debug::fmt(self.as_ref(), f)
    }
}

// ---- `Box<T>` specification laws --------------------------------------------------------------------

/// Dereferencing a `Box<T>` always equals its `view()`.
#[simp]
pub law box_deref_eq_view<T>(b: &Box<T>)
    ensures *b.deref() == b.view()
    by crush([Box::deref::body, Box::as_ref::body]);

/// `Box::new(x)` has view `x` under every `Alloc` handler.
#[simp]
pub law box_new_view<T>(x: T) with Alloc
    ensures Box::new(x).view() == x
    by crush([Box::new::body]);

/// `Box::new(x).into_inner()` returns `x` under every `Alloc` handler.
#[simp]
pub law box_new_into_inner<T>(x: T) with Alloc
    ensures Box::new(x).into_inner() == x
    by crush([Box::new::body, Box::into_inner::body]);

/// Leaking a `Box<T>` and reconstructing it via `Box::from_raw` preserves its view.
#[simp]
pub law box_leak_from_raw_roundtrip<T>(b: Box<T>)
    ensures {
        let (ptr, cell) = b.leak();
        Box::from_raw(ptr, cell).view() == b.view()
    }
    by crush([Box::leak::body, Box::from_raw::body]);
