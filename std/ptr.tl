//! Raw pointer operations over linear ghost permission tokens and token algebra laws (`std/ptr.tl`).
//!
//! Address arithmetic (`add`, `sub`, `offset_from`, casts) takes no token. All memory operations
//! put the marked `ghost` token(s) first after the receiver — or after the leading covered pointer
//! parameter in free functions — with zero `unsafe` blocks.
//!
//! Provides:
//! - re-exports of `PointsTo<T>`, `PointsToArray<T>`, `PointsToBytes`, `TokenIndex`, `slice_of`,
//!   `null`, `null_mut`, `dangling`, and `dangling_mut` from `lang`;
//! - single-cell free helpers (`read`, `take`, `write`, `replace`, `with_mut`, `swap`,
//!   `drop_in_place`);
//! - indexed `PointsToArray<T>` methods (`as_ref_at`, `read_at`, `take_at`, `write_at`,
//!   `replace_at`, `with_mut_at`) on `*const T` and `*mut T`, plus `drop_prefix`;
//! - two-token bulk transfers `copy_nonoverlapping` (`T: Copy`, `ghost &src, ghost &mut dst`) and
//!   `move_nonoverlapping` (any `T`, `ghost &mut src, ghost &mut dst`, leaving the source range
//!   uninitialized);
//! - linear token `split`/`join`/`take`/`put`/`freeze`/`thaw` laws.

use crate::mem::{drop, size_of};
use lang::copy::Copy;
use lang::fnops::FnOnce;
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, usize};
use lang::marker::Discard;
use tactics_api::attrs::simp;

pub use lang::ptr::{dangling, dangling_mut, null, null_mut};
pub use lang::tok::{PointsTo, PointsToArray, PointsToBytes, TokenIndex, slice_of};

// ---- Ghost helpers on `PointsToArray<T>` ------------------------------------------------------------

/// Restores an initialized single-cell token `cell` into uninitialized hole `i < len`,
/// re-establishing `init_prefix(len)` (the syntax rules: `old` on a `&mut` ghost parameter).
pub ghost fn put_init_prefix<T: ?Discard>(
    cells: &mut PointsToArray<T>,
    len: usize,
    i: usize,
    cell: PointsTo<T>,
)
    requires i < len && len <= cells.count() && !cells.is_frozen() && !cells.is_init(i)
    requires cell.addr() == cells.elem_addr(i) && cell.is_init()
    requires forall j in 0usize..cells.count() { j != i ==> (cells.is_init(j) == (j < len)) }
    ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
    ensures cells.init_prefix(len) && cells.value(i) == cell.value()
    ensures forall j in 0usize..len { j != i ==> (cells.value(j) == old(cells).value(j)) }
{
    cells.put(i, cell);
}

/// Extracting slot `i` via `PointsToArray::take` and immediately restoring it via `put` leaves
/// `cells` pointwise unchanged.
pub ghost fn take_put_roundtrip<T: ?Discard>(cells: &mut PointsToArray<T>, i: usize)
    requires i < cells.count() && !cells.is_frozen()
    ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
    ensures forall j in 0usize..cells.count() {
        cells.is_init(j) == old(cells).is_init(j)
            && (old(cells).is_init(j) ==> (cells.value(j) == old(cells).value(j)))
    }
{
    let cell = cells.take(i);
    cells.put(i, cell);
}

/// Kernel specification for single-slot shared borrow from an initialized `PointsToArray<T>` cell
/// without requiring the full array token to be frozen.
#[kernel("Ptr.asRefAt")]
pub ghost fn kernel_ptr_as_ref_at<T>(p: *const T, cells: &PointsToArray<T>, i: usize) -> (r: &T)
    requires cells.base() == p.addr() && i < cells.count() && cells.is_init(i)
    ensures *r == cells.value(i);

/// Cross-crate transparent specification for `*const T::as_ref_at`.
pub open(pub) ghost fn ptr_as_ref_at_def<T>(p: *const T, cells: &PointsToArray<T>, i: usize) -> (r: &T)
    requires cells.base() == p.addr() && i < cells.count() && cells.is_init(i)
    ensures *r == cells.value(i)
{
    kernel_ptr_as_ref_at::<T>(p, cells, i)
}

#[ext_op(ptr_as_ref_at_def)]
fn prim_ptr_as_ref_at<T>(p: *const T, ghost cells: &PointsToArray<T>, i: usize) -> (r: &T) from cells
    requires cells.base() == p.addr() && i < cells.count() && cells.is_init(i)
    ensures r == ptr_as_ref_at_def::<T>(p, cells, i) && *r == cells.value(i);

/// Kernel specification for backward pointer element offset `(p.addr() - count * size_of::<T>())`.
#[kernel("Ptr.sub")]
pub ghost fn kernel_ptr_sub<T>(p: *const T, count: usize) -> (q: *const T)
    requires (count as Int) * (size_of::<T>() as Int) <= (p.addr() as Int)
    ensures (q.addr() as Int) == (p.addr() as Int) - (count as Int) * (size_of::<T>() as Int);

/// Cross-crate transparent specification for `*const T::sub`.
pub open(pub) ghost fn ptr_sub_def<T>(p: *const T, count: usize) -> (q: *const T)
    requires (count as Int) * (size_of::<T>() as Int) <= (p.addr() as Int)
    ensures (q.addr() as Int) == (p.addr() as Int) - (count as Int) * (size_of::<T>() as Int)
{
    kernel_ptr_sub::<T>(p, count)
}

#[ext_op(ptr_sub_def)]
fn prim_ptr_sub<T>(p: *const T, count: usize) -> (q: *const T)
    requires (count as Int) * (size_of::<T>() as Int) <= (p.addr() as Int)
    ensures q == ptr_sub_def::<T>(p, count)
    ensures (q.addr() as Int) == (p.addr() as Int) - (count as Int) * (size_of::<T>() as Int);

// ---- Indexed and bulk methods on `*const T` ---------------------------------------------------------

impl<T> *const T {
    /// Offsets `self` backward by `count` elements of `T` (address arithmetic only; takes no token).
    pub fn sub(self, count: usize) -> (q: *const T)
        requires (count as Int) * (size_of::<T>() as Int) <= (self.addr() as Int)
        ensures (q.addr() as Int) == (self.addr() as Int) - (count as Int) * (size_of::<T>() as Int)
    {
        prim_ptr_sub(self, count)
    }

    /// Signed element distance `(self - origin) / size_of::<T>()` (address arithmetic; takes no token).
    pub fn offset_from(self, origin: *const T) -> (diff: isize)
        requires size_of::<T>() > 0usize
        requires ((self.addr() as Int) - (origin.addr() as Int)) % (size_of::<T>() as Int) == 0
        requires (isize::MIN as Int) <= ((self.addr() as Int) - (origin.addr() as Int)) / (size_of::<T>() as Int)
        requires ((self.addr() as Int) - (origin.addr() as Int)) / (size_of::<T>() as Int) <= (isize::MAX as Int)
        ensures (diff as Int) * (size_of::<T>() as Int) == (self.addr() as Int) - (origin.addr() as Int)
    {
        let a = self.addr();
        let b = origin.addr();
        let sz = size_of::<T>();
        if a >= b {
            isize::narrow((a - b) / sz)
        } else {
            let dist = (b - a) / sz;
            if dist == 0x8000_0000_0000_0000usize {
                isize::MIN
            } else {
                -isize::narrow(dist)
            }
        }
    }

    /// Borrows initialized element `i` from `cells` at `self.add(i)` without copying.
    pub fn as_ref_at(self, ghost cells: &PointsToArray<T>, i: usize) -> (r: &T) from cells
        requires cells.base() == self.addr() && i < cells.count() && cells.is_init(i)
        ensures *r == cells.value(i)
    {
        prim_ptr_as_ref_at(self, ghost cells, i)
    }
}

impl<T: Copy> *const T {
    /// Copies initialized `T: Copy` element `i` from `cells` at `self.add(i)` without mutating `cells`.
    pub fn read_at(self, ghost cells: &PointsToArray<T>, i: usize) -> (v: T)
        requires cells.base() == self.addr() && i < cells.count() && cells.is_init(i)
        ensures v == cells.value(i)
    {
        self.as_ref_at(ghost cells, i).copy()
    }

    /// Copies `count` initialized `T: Copy` elements from `self` (`src`) into uninitialized slots
    /// `0..count` of `dst_ptr` (`dst`), leaving `src` unchanged.
    pub fn copy_nonoverlapping(
        self,
        ghost src: &PointsToArray<T>,
        ghost dst: &mut PointsToArray<T>,
        dst_ptr: *mut T,
        count: usize,
    )
        requires src.base() == self.addr() && dst.base() == dst_ptr.addr() && !dst.is_frozen()
        requires count <= src.count() && count <= dst.count()
        requires forall i in 0usize..count { src.is_init(i) && !dst.is_init(i) }
        ensures dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
        ensures forall i in 0usize..count { dst.is_init(i) && dst.value(i) == src.value(i) }
        ensures forall i in count..dst.count() {
            dst.is_init(i) == old(dst).is_init(i)
                && (old(dst).is_init(i) ==> (dst.value(i) == old(dst).value(i)))
        }
    {
        for i in 0usize..count
            invariant dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
            invariant forall j in 0usize..i { dst.is_init(j) && dst.value(j) == src.value(j) }
            invariant forall j in i..count { !dst.is_init(j) }
            invariant forall j in count..dst.count() {
                dst.is_init(j) == old(dst).is_init(j)
                    && (old(dst).is_init(j) ==> (dst.value(j) == old(dst).value(j)))
            }
        {
            let v = self.read_at(ghost src, i);
            dst_ptr.write_at(ghost dst, i, v);
        }
    }
}

// ---- Indexed and bulk methods on `*mut T` -----------------------------------------------------------

impl<T> *mut T {
    /// Offsets `self` backward by `count` elements of `T` (address arithmetic only; takes no token).
    pub fn sub(self, count: usize) -> (q: *mut T)
        requires (count as Int) * (size_of::<T>() as Int) <= (self.addr() as Int)
        ensures (q.addr() as Int) == (self.addr() as Int) - (count as Int) * (size_of::<T>() as Int)
    {
        self.cast_const().sub(count).cast_mut()
    }

    /// Signed element distance `(self - origin) / size_of::<T>()` (address arithmetic; takes no token).
    pub fn offset_from(self, origin: *const T) -> (diff: isize)
        requires size_of::<T>() > 0usize
        requires ((self.addr() as Int) - (origin.addr() as Int)) % (size_of::<T>() as Int) == 0
        requires (isize::MIN as Int) <= ((self.addr() as Int) - (origin.addr() as Int)) / (size_of::<T>() as Int)
        requires ((self.addr() as Int) - (origin.addr() as Int)) / (size_of::<T>() as Int) <= (isize::MAX as Int)
        ensures (diff as Int) * (size_of::<T>() as Int) == (self.addr() as Int) - (origin.addr() as Int)
    {
        self.cast_const().offset_from(origin)
    }

    /// Borrows initialized element `i` from `cells` at `self.add(i)`.
    pub fn as_ref_at(self, ghost cells: &PointsToArray<T>, i: usize) -> (r: &T) from cells
        requires cells.base() == self.addr() && i < cells.count() && cells.is_init(i)
        ensures *r == cells.value(i)
    {
        self.cast_const().as_ref_at(ghost cells, i)
    }

    /// Moves initialized element `i` out of `cells` at `self.add(i)`, leaving slot `i` uninitialized.
    pub fn take_at(self, ghost cells: &mut PointsToArray<T>, i: usize) -> (v: T)
        requires cells.base() == self.addr() && !cells.is_frozen() && i < cells.count() && cells.is_init(i)
        ensures v == old(cells).value(i)
        ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
        ensures !cells.is_init(i)
        ensures forall j in 0usize..cells.count() {
            j != i ==> (cells.is_init(j) == old(cells).is_init(j)
                && (old(cells).is_init(j) ==> (cells.value(j) == old(cells).value(j))))
        }
    {
        let ghost mut cell = cells.take(i);
        defer { ghost cells.put(i, cell); }
        self.add(i).take(ghost &mut cell)
    }

    /// Writes `x` into uninitialized slot `i` of `cells` at `self.add(i)` without dropping prior bytes.
    pub fn write_at(self, ghost cells: &mut PointsToArray<T>, i: usize, x: T)
        requires cells.base() == self.addr() && !cells.is_frozen() && i < cells.count() && !cells.is_init(i)
        ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
        ensures cells.is_init(i) && cells.value(i) == x
        ensures forall j in 0usize..cells.count() {
            j != i ==> (cells.is_init(j) == old(cells).is_init(j)
                && (old(cells).is_init(j) ==> (cells.value(j) == old(cells).value(j))))
        }
    {
        self.add(i).write(ghost &mut cells[i], x);
    }

    /// Replaces initialized slot `i` of `cells` at `self.add(i)` with `x` and returns the prior value.
    pub fn replace_at(self, ghost cells: &mut PointsToArray<T>, i: usize, x: T) -> (prev: T)
        requires cells.base() == self.addr() && !cells.is_frozen() && i < cells.count() && cells.is_init(i)
        ensures prev == old(cells).value(i)
        ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
        ensures cells.is_init(i) && cells.value(i) == x
        ensures forall j in 0usize..cells.count() {
            j != i ==> (cells.is_init(j) == old(cells).is_init(j)
                && (old(cells).is_init(j) ==> (cells.value(j) == old(cells).value(j))))
        }
    {
        self.add(i).replace(ghost &mut cells[i], x)
    }

    /// Runs `f` with an in-place `&mut T` borrow of initialized slot `i` of `cells`, restoring the
    /// cell token on both normal returns and `ctl` abort exits.
    pub fn with_mut_at<R, effect E, F: FnOnce(&mut T) -> R with E>(
        self,
        ghost cells: &mut PointsToArray<T>,
        i: usize,
        f: F,
    ) -> (r: R) with E
        requires cells.base() == self.addr() && !cells.is_frozen() && i < cells.count() && cells.is_init(i)
        requires f.requires(cells.value(i))
        ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
        ensures cells.is_init(i) && f.ensures(old(cells).value(i), cells.value(i), r)
        ensures forall j in 0usize..cells.count() {
            j != i ==> (cells.is_init(j) == old(cells).is_init(j)
                && (old(cells).is_init(j) ==> (cells.value(j) == old(cells).value(j))))
        }
        exits cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
        exits cells.is_init(i) && f.exits(old(cells).value(i), cells.value(i))
        exits forall j in 0usize..cells.count() {
            j != i ==> (cells.is_init(j) == old(cells).is_init(j)
                && (old(cells).is_init(j) ==> (cells.value(j) == old(cells).value(j))))
        }
    {
        let ghost mut cell = cells.take(i);
        defer { ghost cells.put(i, cell); }
        self.add(i).with_mut(ghost &mut cell, f)
    }

    /// Moves `count` initialized elements of any `T` from `self` (`src`) into uninitialized slots
    /// `0..count` of `dst_ptr` (`dst`), leaving `src[0..count]` uninitialized.
    pub fn move_nonoverlapping(
        self,
        ghost src: &mut PointsToArray<T>,
        ghost dst: &mut PointsToArray<T>,
        dst_ptr: *mut T,
        count: usize,
    )
        requires src.base() == self.addr() && !src.is_frozen()
        requires dst.base() == dst_ptr.addr() && !dst.is_frozen()
        requires count <= src.count() && count <= dst.count()
        requires forall i in 0usize..count { src.is_init(i) && !dst.is_init(i) }
        ensures src.base() == old(src).base() && src.count() == old(src).count() && !src.is_frozen()
        ensures dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
        ensures forall i in 0usize..count { !src.is_init(i) && dst.is_init(i) && dst.value(i) == old(src).value(i) }
        ensures forall i in count..src.count() {
            src.is_init(i) == old(src).is_init(i)
                && (old(src).is_init(i) ==> (src.value(i) == old(src).value(i)))
        }
        ensures forall i in count..dst.count() {
            dst.is_init(i) == old(dst).is_init(i)
                && (old(dst).is_init(i) ==> (dst.value(i) == old(dst).value(i)))
        }
    {
        for i in 0usize..count
            invariant src.base() == old(src).base() && src.count() == old(src).count() && !src.is_frozen()
            invariant dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
            invariant forall j in 0usize..i { !src.is_init(j) && dst.is_init(j) && dst.value(j) == old(src).value(j) }
            invariant forall j in i..count { src.is_init(j) && src.value(j) == old(src).value(j) && !dst.is_init(j) }
            invariant forall j in count..src.count() {
                src.is_init(j) == old(src).is_init(j)
                    && (old(src).is_init(j) ==> (src.value(j) == old(src).value(j)))
            }
            invariant forall j in count..dst.count() {
                dst.is_init(j) == old(dst).is_init(j)
                    && (old(dst).is_init(j) ==> (dst.value(j) == old(dst).value(j)))
            }
        {
            let v = self.take_at(ghost src, i);
            dst_ptr.write_at(ghost dst, i, v);
        }
    }
}

impl<T: Copy> *mut T {
    /// Copies initialized `T: Copy` element `i` from `cells` at `self.add(i)` without mutating `cells`.
    pub fn read_at(self, ghost cells: &PointsToArray<T>, i: usize) -> (v: T)
        requires cells.base() == self.addr() && i < cells.count() && cells.is_init(i)
        ensures v == cells.value(i)
    {
        self.cast_const().read_at(ghost cells, i)
    }

    /// Copies `count` initialized `T: Copy` elements from `self` (`src`) into uninitialized slots
    /// `0..count` of `dst_ptr` (`dst`), leaving `src` unchanged.
    pub fn copy_nonoverlapping(
        self,
        ghost src: &PointsToArray<T>,
        ghost dst: &mut PointsToArray<T>,
        dst_ptr: *mut T,
        count: usize,
    )
        requires src.base() == self.addr() && dst.base() == dst_ptr.addr() && !dst.is_frozen()
        requires count <= src.count() && count <= dst.count()
        requires forall i in 0usize..count { src.is_init(i) && !dst.is_init(i) }
        ensures dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
        ensures forall i in 0usize..count { dst.is_init(i) && dst.value(i) == src.value(i) }
        ensures forall i in count..dst.count() {
            dst.is_init(i) == old(dst).is_init(i)
                && (old(dst).is_init(i) ==> (dst.value(i) == old(dst).value(i)))
        }
    {
        self.cast_const().copy_nonoverlapping(ghost src, ghost dst, dst_ptr, count);
    }
}

// ---- Free-function raw pointer helpers (pointer first, then `ghost` token(s)) -----------------------

/// Free-function wrapper for single-cell `p.read(ghost cell)` (`T: Copy`).
pub fn read<T: Copy>(p: *const T, ghost cell: &PointsTo<T>) -> (v: T)
    requires cell.addr() == p.addr() && cell.is_init()
    ensures v == cell.value()
{
    p.read(ghost cell)
}

/// Free-function wrapper for single-cell move-out `p.take(ghost cell)`.
pub fn take<T>(p: *mut T, ghost cell: &mut PointsTo<T>) -> (v: T)
    requires cell.addr() == p.addr() && cell.is_init()
    ensures v == old(cell).value() && cell.addr() == old(cell).addr() && !cell.is_init()
{
    p.take(ghost cell)
}

/// Free-function wrapper for single-cell `p.write(ghost cell, x)`.
pub fn write<T>(p: *mut T, ghost cell: &mut PointsTo<T>, x: T)
    requires cell.addr() == p.addr() && !cell.is_init()
    ensures cell.addr() == old(cell).addr() && cell.is_init() && cell.value() == x
{
    p.write(ghost cell, x);
}

/// Free-function wrapper for single-cell `p.replace(ghost cell, x)`.
pub fn replace<T>(p: *mut T, ghost cell: &mut PointsTo<T>, x: T) -> (prev: T)
    requires cell.addr() == p.addr() && cell.is_init()
    ensures prev == old(cell).value() && cell.addr() == old(cell).addr() && cell.is_init() && cell.value() == x
{
    p.replace(ghost cell, x)
}

/// Free-function wrapper for single-cell in-place `p.with_mut(ghost cell, f)`.
pub fn with_mut<T, R, effect E, F: FnOnce(&mut T) -> R with E>(
    p: *mut T,
    ghost cell: &mut PointsTo<T>,
    f: F,
) -> (r: R) with E
    requires cell.addr() == p.addr() && cell.is_init() && f.requires(cell.value())
    ensures cell.addr() == old(cell).addr() && cell.is_init() && f.ensures(old(cell).value(), cell.value(), r)
    exits cell.addr() == old(cell).addr() && cell.is_init() && f.exits(old(cell).value(), cell.value())
{
    p.with_mut(ghost cell, f)
}

/// Exchanges the initialized values of two disjoint single cells `a` (`ca`) and `b` (`cb`).
pub fn swap<T>(a: *mut T, ghost ca: &mut PointsTo<T>, b: *mut T, ghost cb: &mut PointsTo<T>)
    requires ca.addr() == a.addr() && ca.is_init() && cb.addr() == b.addr() && cb.is_init()
    ensures ca.addr() == old(ca).addr() && ca.is_init() && ca.value() == old(cb).value()
    ensures cb.addr() == old(cb).addr() && cb.is_init() && cb.value() == old(ca).value()
{
    let va = a.take(ghost ca);
    let vb = b.replace(ghost cb, va);
    a.write(ghost ca, vb);
}

/// Moves the value out of `p` (`cell`) and runs its destructor (`with T::Drop`), leaving `cell` uninitialized.
pub fn drop_in_place<T>(p: *mut T, ghost cell: &mut PointsTo<T>) with T::Drop
    requires cell.addr() == p.addr() && cell.is_init()
    ensures cell.addr() == old(cell).addr() && !cell.is_init()
{
    drop(p.take(ghost cell));
}

/// Drops the initialized prefix `0..len` of `cells` at `p`, leaving all `count()` slots uninitialized
/// (`Vec::drop`).
pub fn drop_prefix<T>(p: *mut T, ghost cells: &mut PointsToArray<T>, len: usize) with T::Drop
    requires cells.base() == p.addr() && !cells.is_frozen() && len <= cells.count() && cells.init_prefix(len)
    ensures cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
    ensures cells.init_prefix(0usize)
{
    for i in 0usize..len
        invariant cells.base() == old(cells).base() && cells.count() == old(cells).count() && !cells.is_frozen()
        invariant forall j in 0usize..cells.count() { cells.is_init(j) == (i <= j && j < len) }
    {
        drop(p.take_at(ghost cells, i));
    }
}

/// Free-function two-token copy of `count` `T: Copy` values from `src_ptr` (`src`) to `dst_ptr` (`dst`).
pub fn copy_nonoverlapping<T: Copy>(
    src_ptr: *const T,
    ghost src: &PointsToArray<T>,
    dst_ptr: *mut T,
    ghost dst: &mut PointsToArray<T>,
    count: usize,
)
    requires src.base() == src_ptr.addr() && dst.base() == dst_ptr.addr() && !dst.is_frozen()
    requires count <= src.count() && count <= dst.count()
    requires forall i in 0usize..count { src.is_init(i) && !dst.is_init(i) }
    ensures dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
    ensures forall i in 0usize..count { dst.is_init(i) && dst.value(i) == src.value(i) }
    ensures forall i in count..dst.count() {
        dst.is_init(i) == old(dst).is_init(i)
            && (old(dst).is_init(i) ==> (dst.value(i) == old(dst).value(i)))
    }
{
    src_ptr.copy_nonoverlapping(ghost src, ghost dst, dst_ptr, count);
}

/// Free-function two-token move of `count` values from `src_ptr` (`src`) to `dst_ptr` (`dst`),
/// leaving `src[0..count]` uninitialized.
pub fn move_nonoverlapping<T>(
    src_ptr: *mut T,
    ghost src: &mut PointsToArray<T>,
    dst_ptr: *mut T,
    ghost dst: &mut PointsToArray<T>,
    count: usize,
)
    requires src.base() == src_ptr.addr() && !src.is_frozen()
    requires dst.base() == dst_ptr.addr() && !dst.is_frozen()
    requires count <= src.count() && count <= dst.count()
    requires forall i in 0usize..count { src.is_init(i) && !dst.is_init(i) }
    ensures src.base() == old(src).base() && src.count() == old(src).count() && !src.is_frozen()
    ensures dst.base() == old(dst).base() && dst.count() == old(dst).count() && !dst.is_frozen()
    ensures forall i in 0usize..count { !src.is_init(i) && dst.is_init(i) && dst.value(i) == old(src).value(i) }
    ensures forall i in count..src.count() {
        src.is_init(i) == old(src).is_init(i)
            && (old(src).is_init(i) ==> (src.value(i) == old(src).value(i)))
    }
    ensures forall i in count..dst.count() {
        dst.is_init(i) == old(dst).is_init(i)
            && (old(dst).is_init(i) ==> (dst.value(i) == old(dst).value(i)))
    }
{
    src_ptr.move_nonoverlapping(ghost src, ghost dst, dst_ptr, count);
}

/// Free-function wrapper for `p.offset_from(origin)` (address arithmetic only; takes no token).
pub fn offset_from<T>(p: *const T, origin: *const T) -> (diff: isize)
    requires size_of::<T>() > 0usize
    requires ((p.addr() as Int) - (origin.addr() as Int)) % (size_of::<T>() as Int) == 0
    requires (isize::MIN as Int) <= ((p.addr() as Int) - (origin.addr() as Int)) / (size_of::<T>() as Int)
    requires ((p.addr() as Int) - (origin.addr() as Int)) / (size_of::<T>() as Int) <= (isize::MAX as Int)
    ensures (diff as Int) * (size_of::<T>() as Int) == (p.addr() as Int) - (origin.addr() as Int)
{
    p.offset_from(origin)
}

// ---- Linear token and pointer laws ------------------------------------------------------------------

/// Adding `0` to a raw pointer preserves its address.
#[simp]
pub law ptr_add_zero<T>(p: *const T)
    ensures p.add(0usize).addr() == p.addr()
    by crush([<*const T>::add::ensures(p, 0usize)]);

/// Slot address `cells.elem_addr(i)` agrees with `p.add(i).addr()` when `cells.base() == p.addr()`.
#[kernel("Ptr.elemAddr_eq_add")]
pub law elem_addr_eq_add<T>(p: *const T, cells: &PointsToArray<T>, i: usize)
    requires cells.base() == p.addr() && i <= cells.count()
    ensures p.add(i).addr() == cells.elem_addr(i);

/// `PointsToArray::split` partitions the slot count and places `hi` at `elem_addr(mid)`.
pub ghost fn array_split_parts<T: ?Discard>(
    tok: PointsToArray<T>,
    mid: usize,
) -> (lo: PointsToArray<T>, hi: PointsToArray<T>)
    requires mid <= tok.count() && !tok.is_frozen()
    ensures lo.base() == tok.base() && lo.count() == mid && !lo.is_frozen()
    ensures hi.base() == tok.elem_addr(mid) && hi.count() == (tok.count() - mid) && !hi.is_frozen()
{
    tok.split(mid)
}

/// `PointsToArray::split` followed by `PointsToArray::join` restores the original base, count, and init mask.
pub ghost fn array_split_join<T: ?Discard>(
    tok: PointsToArray<T>,
    mid: usize,
) -> (whole: PointsToArray<T>)
    requires mid <= tok.count() && !tok.is_frozen()
    ensures whole.base() == tok.base() && whole.count() == tok.count() && !whole.is_frozen()
    ensures forall j in 0usize..tok.count() { whole.is_init(j) == tok.is_init(j) }
{
    let (lo, hi) = tok.split(mid);
    lo.join(hi)
}

/// `PointsToArray::join` sums slot counts and preserves base address and mutable status.
pub ghost fn array_join_count<T: ?Discard>(
    lo: PointsToArray<T>,
    hi: PointsToArray<T>,
) -> (whole: PointsToArray<T>)
    requires !lo.is_frozen() && !hi.is_frozen() && hi.base() == lo.elem_addr(lo.count())
    ensures whole.base() == lo.base() && whole.count() == (lo.count() + hi.count()) && !whole.is_frozen()
{
    lo.join(hi)
}

/// Freezing a fully initialized `PointsToArray<T>` and thawing it restores mutability and all values.
pub ghost fn array_freeze_thaw<T: ?Discard>(tok: PointsToArray<T>) -> (thawed: PointsToArray<T>)
    requires !tok.is_frozen() && forall j in 0usize..tok.count() { tok.is_init(j) }
    ensures thawed.base() == tok.base() && thawed.count() == tok.count() && !thawed.is_frozen()
    ensures forall j in 0usize..tok.count() { thawed.is_init(j) && thawed.value(j) == tok.value(j) }
{
    tok.freeze().thaw()
}

/// Thawing a frozen `PointsToArray<T>` and re-freezing it preserves the frozen state and all values.
pub ghost fn array_thaw_freeze<T: ?Discard>(tok: PointsToArray<T>) -> (frozen: PointsToArray<T>)
    requires tok.is_frozen() && forall j in 0usize..tok.count() { tok.is_init(j) }
    ensures frozen.base() == tok.base() && frozen.count() == tok.count() && frozen.is_frozen()
    ensures forall j in 0usize..tok.count() { frozen.is_init(j) && frozen.value(j) == tok.value(j) }
{
    tok.thaw().freeze()
}

/// `PointsToBytes::split` partitions the byte span `[base, base + size)` at `mid`.
pub ghost fn bytes_split_parts(
    blk: PointsToBytes,
    mid: usize,
) -> (lo: PointsToBytes, hi: PointsToBytes)
    requires mid <= blk.size()
    ensures lo.base() == blk.base() && lo.size() == mid
    ensures hi.base() == (blk.base() + mid) && hi.size() == (blk.size() - mid)
{
    blk.split(mid)
}

/// `PointsToBytes::split` followed by `PointsToBytes::join` restores base address and byte length.
pub ghost fn bytes_split_join(blk: PointsToBytes, mid: usize) -> (whole: PointsToBytes)
    requires mid <= blk.size()
    ensures whole.base() == blk.base() && whole.size() == blk.size()
{
    let (lo, hi) = blk.split(mid);
    lo.join(hi)
}

/// `PointsToArray::prefix(n)` has length `n` and agrees pointwise with `cells.value(j)`.
pub law array_prefix_spec<T>(cells: &PointsToArray<T>, n: usize)
    requires n <= cells.count() && forall j in 0usize..n { cells.is_init(j) }
    ensures cells.prefix(n).len() == (n as Nat)
    ensures forall j in 0usize..n { cells.prefix(n).index_at(j as Nat) == cells.value(j) }
{
    by crush([PointsToArray::prefix::ensures(cells, n)])
}

/// `slice_of` over a frozen `PointsToArray<T>` yields a `&[T]` matching `cells.value(i)`.
pub law slice_of_elements<T>(p: *const T, cells: &PointsToArray<T>, len: usize)
    requires cells.is_frozen() && cells.base() == p.addr() && len <= cells.count()
    ensures slice_of(p, cells, len).len() == len
    ensures forall i in 0usize..len { slice_of(p, cells, len)[i] == cells.value(i) }
{
    by crush([slice_of::ensures(p, cells, len)])
}
