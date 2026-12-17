//! Contiguous growable heap array `Vec<T>` over `PointsToArray<T>` linear tokens (`std/alloc/vec.tl`).:
//!
//! - private fields `ptr: *mut T`, `cap: usize`, `len: usize`, `ghost cells: PointsToArray<T>`;
//! - struct invariant tying `cells.base() == ptr.addr()`, `cells.count() == cap`, `len <= cap`,
//!   exact non-overflowing `cap * size_of::<T>() <= isize::MAX`, `!cells.is_frozen()`, and
//!   `cells.init_prefix(len)`;
//! - `impl<T> View for Vec<T>` viewing `self` as `Seq<T> = self.cells.prefix(self.len)`;
//! - `update` returning exec `(r: R)` and re-packing `cells` via `defer` on both normal returns
//!   and `ctl` abort exits;
//! - `Deref` / `DerefMut` (`Target = [T]`), `Index` / `IndexMut` on `usize` and slice ranges;
//! - `impl<T> Drop for Vec<T>` with `effect E = Alloc + T::Drop`.
//!
//! All trait implementations are written by hand (no `#[derive]` inside `std`).

use crate::alloc::alloc::{
    Alloc, TryAllocArray, alloc_array, array_size_fits, check_array_size, checked_cap_add,
    dealloc_array, try_alloc_array, valid_array_layout,
};
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::hash::{Hash, Hasher};
use crate::iter::{DoubleEndedIterator, ExactSizeIterator};
use crate::mem::{drop, replace, size_of};
use crate::ptr::drop_prefix;
use crate::slice::{SliceIter, slice_ref_seq};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::deref::{Deref, DerefMut};
use lang::drop::Drop;
use lang::fnops::{FnMut, FnOnce};
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, usize};
use lang::iter::{IntoIter, Iterator};
use lang::ops::{Index, IndexMut};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::ptr::dangling_mut;
use lang::range::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use lang::seq::Seq;
use lang::tok::{PointsToArray, slice_of};
use tactics_api::attrs::simp;

// ---- Internal frozen-prefix and mutable-slice token helpers -----------------------------------------

/// Shared frozen view over the initialized `0..len` prefix of a mutable `PointsToArray<T>`.
#[kernel("Pcb.Tok.Cells")]
ghost fn borrow_frozen_prefix<T>(
    cells: &PointsToArray<T>,
    len: usize,
) -> (frozen: &PointsToArray<T>) from cells
    requires !cells.is_frozen() && len <= cells.count() && cells.init_prefix(len)
    ensures frozen.is_frozen() && frozen.base() == cells.base() && frozen.count() == len
    ensures forall i in 0usize..len { frozen.is_init(i) && frozen.value(i) == cells.value(i) };

/// Splits the initialized `0..len` prefix off `cells` in place, leaving uninitialized `len..cap`.
#[prim("tok.cells_split")]
ghost fn split_init_prefix<T>(
    cells: &mut PointsToArray<T>,
    len: usize,
) -> (prefix: PointsToArray<T>)
    requires !cells.is_frozen() && len <= cells.count() && cells.init_prefix(len)
    ensures prefix.base() == old(cells).base() && prefix.count() == len && !prefix.is_frozen()
    ensures prefix.init_prefix(len)
    ensures forall j in 0usize..len { prefix.value(j) == old(cells).value(j) }
    ensures cells.base() == old(cells).elem_addr(len) && cells.count() == (old(cells).count() - len)
    ensures !cells.is_frozen() && cells.init_prefix(0usize);

/// Rejoins a mutated `0..len` prefix token back onto the uninitialized `len..cap` tail in `cells`.
#[prim("tok.cells_join")]
ghost fn join_init_prefix<T>(
    cells: &mut PointsToArray<T>,
    len: usize,
    prefix: PointsToArray<T>,
)
    requires !cells.is_frozen() && !prefix.is_frozen() && prefix.count() == len && prefix.init_prefix(len)
    requires cells.base() == prefix.elem_addr(len) && cells.init_prefix(0usize)
    ensures cells.base() == prefix.base() && cells.count() == (len + old(cells).count())
    ensures !cells.is_frozen() && cells.init_prefix(len)
    ensures forall j in 0usize..len { cells.value(j) == prefix.value(j) };

/// Invokes non-escaping `f` on `&mut [T]` backed by the `0..len` sub-token `(ptr, cells)`.
#[prim("tok.slice_of")]
fn with_mut_slice_raw<T, R, effect E, F: FnOnce(&mut [T]) -> R with E>(
    ptr: *mut T,
    ghost cells: &mut PointsToArray<T>,
    len: usize,
    f: F,
) -> (r: R) with E
    requires cells.base() == ptr.addr() && !cells.is_frozen() && cells.count() == len && cells.init_prefix(len)
    requires f.requires(cells.prefix(len))
    ensures cells.base() == old(cells).base() && cells.count() == len && !cells.is_frozen()
    ensures cells.init_prefix(len) && f.ensures(old(cells).prefix(len), cells.prefix(len), r)
    exits cells.base() == old(cells).base() && cells.count() == len && !cells.is_frozen()
    exits cells.init_prefix(len) && f.exits(old(cells).prefix(len), cells.prefix(len));

// ---- `Vec<T>` definition and `View` -----------------------------------------------------------------

/// Contiguous heap-allocated growable array backed by a linear `PointsToArray<T>` token.
pub struct Vec<T> {
    ptr: *mut T,
    cap: usize,
    len: usize,
    ghost cells: PointsToArray<T>,
} invariant {
    self.cells.base() == self.ptr.addr()
        && !self.ptr.is_null()
        && self.cells.count() == self.cap
        && self.len <= self.cap
        && (self.cap as Int) * (size_of::<T>() as Int) <= (isize::MAX as Int)
        && !self.cells.is_frozen()
        && self.cells.init_prefix(self.len)
}

impl<T> View for Vec<T> {
    ghost type V = Seq<T>;

    ghost fn view(&self) -> Seq<T> {
        self.cells.prefix(self.len)
    }
}

// ---- Inherent methods on `Vec<T>` -------------------------------------------------------------------

impl<T> Vec<T> {
    /// Creates an empty `Vec<T>` without allocating (empty effect row).
    pub fn new() -> (v: Vec<T>)
        ensures v.len() == 0usize && v.capacity() == 0usize && v.view() == Seq::empty()
    {
        let p = dangling_mut::<T>();
        Vec {
            ptr: p,
            cap: 0usize,
            len: 0usize,
            ghost cells: PointsToArray::empty(p.addr()),
        }
    }

    /// Creates an empty `Vec<T>` with pre-allocated room for at least `cap` elements.
    ///
    /// Stops the program through the allocator's out-of-memory exit when `cap` slots of `T` do not
    /// fit one allocation or the allocator refuses.
    pub fn with_capacity(cap: usize) -> (v: Vec<T>) with Alloc
        ensures v.len() == 0usize && v.capacity() >= cap && v.view() == Seq::empty()
    {
        check_array_size(cap, size_of::<T>());
        let (ptr, ghost cells) = alloc_array::<T>(cap);
        Vec { ptr, cap, len: 0usize, ghost cells }
    }

    /// Fallible `with_capacity`, returning `Option::None` if the allocator refuses.
    /// Also returns `Option::None` when `cap` slots of `T` do not fit one allocation.
    pub fn try_with_capacity(cap: usize) -> (r: Option<Vec<T>>) with Alloc
        ensures match r {
            Option::Some(v) => v.len() == 0usize && v.capacity() >= cap && v.view() == Seq::empty(),
            Option::None => cap > 0usize && size_of::<T>() > 0usize,
        }
    {
        if !array_size_fits(cap, size_of::<T>()) {
            return Option::None;
        }
        match try_alloc_array::<T>(cap) {
            TryAllocArray::Ok { ptr, ghost cells } => Option::Some(Vec {
                ptr,
                cap,
                len: 0usize,
                ghost cells,
            }),
            TryAllocArray::Oom => Option::None,
        }
    }

    /// Builds a `Vec<T>` from a fixed array `[T; N]` (`Vec::from([..])`).
    pub fn from<const N: usize>(xs: [T; N]) -> (v: Vec<T>) with Alloc + T::Drop
        ensures v.len() == N && v.view() == Seq::from::<N>(xs)
    {
        let mut v = Vec::with_capacity(N);
        for x in it: xs
            invariant (v.len() as Nat) == it.seen().len()
            invariant it.seen().len() + it.remaining().len() == (N as Nat)
            invariant v.capacity() >= N
            invariant v.view() == it.seen()
        {
            v.push(x);
        }
        v
    }

    /// Number of initialized elements in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len() && valid_array_layout::<T>(n)
    {
        self.len
    }

    /// Whether `self` holds zero elements.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Allocated slot capacity of `self`.
    pub fn capacity(&self) -> (c: usize)
        ensures self.len() <= c && valid_array_layout::<T>(c)
    {
        self.cap
    }

    /// Raw pointer to the backing buffer (dangling when `self.capacity() == 0`).
    pub fn as_ptr(&self) -> (p: *const T)
        ensures !p.is_null()
    {
        self.ptr.cast_const()
    }

    /// Borrows all initialized elements as a zero-copy shared slice `&[T]`.
    pub fn as_slice(&self) -> (s: &[T])
        ensures s.len() == self.len() && s.view() == self.view()
    {
        if self.len == 0usize {
            &[]
        } else {
            let ghost frozen = borrow_frozen_prefix(&self.cells, self.len);
            slice_of(self.ptr.cast_const(), ghost frozen, self.len)
        }
    }

    /// Checked element lookup returning `Option::Some(&self[i])` when `i < self.len()`.
    pub fn get(&self, i: usize) -> (r: Option<&T>)
        ensures match r {
            Option::Some(v) => i < self.len() && *v == self.view()[i as Nat],
            Option::None => i >= self.len(),
        }
    {
        if i < self.len {
            Option::Some(self.ptr.as_ref_at(ghost &self.cells, i))
        } else {
            Option::None
        }
    }

    /// Returns a reference to the first element, or `Option::None` if empty.
    pub fn first(&self) -> (r: Option<&T>)
        ensures match r {
            Option::Some(v) => self.len() > 0usize && *v == self.view()[0],
            Option::None => self.len() == 0usize,
        }
    {
        self.get(0usize)
    }

    /// Returns a reference to the last element, or `Option::None` if empty.
    pub fn last(&self) -> (r: Option<&T>)
        ensures match r {
            Option::Some(v) => self.len() > 0usize && *v == self.view()[(self.len() - 1usize) as Nat],
            Option::None => self.len() == 0usize,
        }
    {
        if self.len == 0usize {
            Option::None
        } else {
            self.get(self.len - 1usize)
        }
    }

    /// Returns a double-ended exact-size iterator over `&T` elements of `self`.
    pub fn iter(&self) -> (it: SliceIter<T>)
        ensures it.seen() == Seq::empty()
        ensures it.remaining() == slice_ref_seq(self.as_slice(), 0usize, self.len())
    {
        SliceIter::new(self.as_slice())
    }

    /// Ensures capacity for at least `additional` more elements beyond `self.len()`.
    ///
    /// Stops the program through the allocator's out-of-memory exit when `self.len() + additional`
    /// slots of `T` do not fit one allocation or the allocator refuses.
    pub fn reserve(&mut self, additional: usize) with Alloc
        ensures self.view() == old(self).view()
        ensures (self.capacity() as Int) >= (self.len() as Int) + (additional as Int)
    {
        if additional <= (self.cap - self.len) {
            return;
        }
        let needed = checked_cap_add(self.len, additional);
        let sz = size_of::<T>();
        let max_bytes: usize = isize::MAX.cast_unsigned();
        let new_cap = if self.cap == 0usize {
            if needed < 4usize && (sz == 0usize || 4usize <= (max_bytes / sz)) {
                4usize
            } else {
                needed
            }
        } else if self.cap <= (usize::MAX / 2usize)
            && (self.cap * 2usize) >= needed
            && (sz == 0usize || (self.cap * 2usize) <= (max_bytes / sz))
        {
            self.cap * 2usize
        } else {
            needed
        };
        check_array_size(new_cap, sz);
        let (new_ptr, ghost mut new_cells) = alloc_array::<T>(new_cap);
        self.ptr.move_nonoverlapping(ghost &mut self.cells, ghost &mut new_cells, new_ptr, self.len);
        let old_ptr = self.ptr;
        let old_cap = self.cap;
        let ghost old_cells = replace(&mut self.cells, new_cells);
        self.ptr = new_ptr;
        self.cap = new_cap;
        dealloc_array(old_ptr, ghost old_cells, old_cap);
    }

    /// Fallible `reserve`, returning `Option::None` while leaving `self` unchanged when
    /// `self.len() + additional` slots of `T` do not fit one allocation or the allocator refuses.
    pub fn try_reserve(&mut self, additional: usize) -> (r: Option<()>) with Alloc
        ensures self.view() == old(self).view()
        ensures match r {
            Option::Some(()) => (self.capacity() as Int) >= (self.len() as Int) + (additional as Int),
            Option::None => self.capacity() == old(self).capacity(),
        }
    {
        if additional <= (self.cap - self.len) {
            return Option::Some(());
        }
        if additional > (usize::MAX - self.len) {
            return Option::None;
        }
        let needed = self.len + additional;
        if !array_size_fits(needed, size_of::<T>()) {
            return Option::None;
        }
        match try_alloc_array::<T>(needed) {
            TryAllocArray::Ok { ptr: new_ptr, ghost cells: mut new_cells } => {
                self.ptr.move_nonoverlapping(
                    ghost &mut self.cells,
                    ghost &mut new_cells,
                    new_ptr,
                    self.len,
                );
                let old_ptr = self.ptr;
                let old_cap = self.cap;
                let ghost old_cells = replace(&mut self.cells, new_cells);
                self.ptr = new_ptr;
                self.cap = needed;
                dealloc_array(old_ptr, ghost old_cells, old_cap);
                Option::Some(())
            }
            TryAllocArray::Oom => Option::None,
        }
    }

    /// Shrinks the allocated capacity to `self.len()`, preserving all elements.
    pub fn shrink_to_fit(&mut self) with Alloc
        ensures self.view() == old(self).view() && self.capacity() == self.len()
    {
        if self.cap == self.len {
            return;
        }
        let (new_ptr, ghost mut new_cells) = alloc_array::<T>(self.len);
        self.ptr.move_nonoverlapping(ghost &mut self.cells, ghost &mut new_cells, new_ptr, self.len);
        let old_ptr = self.ptr;
        let old_cap = self.cap;
        let ghost old_cells = replace(&mut self.cells, new_cells);
        self.ptr = new_ptr;
        self.cap = self.len;
        dealloc_array(old_ptr, ghost old_cells, old_cap);
    }

    /// Internal doubling growth step used by `push`; stops the program like `reserve`.
    fn grow(&mut self) with Alloc
        ensures self.view() == old(self).view() && self.len() < self.capacity()
    {
        self.reserve(1usize);
    }

    /// Appends `x` to the back of `self`, doubling capacity on growth.
    ///
    /// Amortized O(1) time; fast path writes directly into `self.ptr.add(self.len)` with no
    /// allocation when `self.len < self.cap`. Growth stops the program through the allocator's
    /// out-of-memory exit when the larger buffer does not fit or is refused.
    pub fn push(&mut self, x: T) with Alloc
        ensures self.view() == old(self).view().push(x)
    {
        if self.len == self.cap {
            self.grow();
        }
        self.ptr.add(self.len).write(ghost &mut self.cells[self.len], x);
        self.len += 1usize;
    }

    /// Fallible `push`: returns `Option::None` on success or `Option::Some(x)` if growth does not
    /// fit one allocation or hits OOM.
    pub fn try_push(&mut self, x: T) -> (r: Option<T>) with Alloc
        ensures match r {
            Option::None => self.view() == old(self).view().push(x),
            Option::Some(back) => back == x && self.view() == old(self).view(),
        }
    {
        if self.len == self.cap {
            if self.try_reserve(1usize).is_none() {
                return Option::Some(x);
            }
        }
        self.ptr.add(self.len).write(ghost &mut self.cells[self.len], x);
        self.len += 1usize;
        Option::None
    }

    /// Removes and returns the last element of `self`, or `Option::None` when empty (O(1), pure).
    pub fn pop(&mut self) -> (r: Option<T>)
        ensures match r {
            Option::Some(v) => old(self).len() > 0usize
                && v == old(self).view()[(old(self).len() - 1usize) as Nat]
                && self.view() == old(self).view().subrange(0, (old(self).len() - 1usize) as Nat),
            Option::None => old(self).len() == 0usize && self.view() == Seq::empty(),
        }
    {
        if self.len == 0usize {
            Option::None
        } else {
            self.len -= 1usize;
            Option::Some(self.ptr.take_at(ghost &mut self.cells, self.len))
        }
    }

    /// Inserts `x` at index `idx <= self.len()`, shifting elements `idx..len` right by one.
    pub fn insert(&mut self, idx: usize, x: T) with Alloc
        requires idx <= self.len()
        ensures self.len() == old(self).len() + 1usize
        ensures self.view() == old(self).view().subrange(0, idx as Nat).push(x)
            ++ old(self).view().subrange(idx as Nat, old(self).len() as Nat)
    {
        if self.len == self.cap {
            self.grow();
        }
        let orig_len = self.len;
        let mut pos = orig_len;
        while pos > idx
            invariant idx <= pos && pos <= orig_len && orig_len < self.cap
            invariant self.len == orig_len && self.cells.base() == self.ptr.addr()
            invariant self.cells.count() == self.cap && !self.cells.is_frozen()
            invariant forall j in 0usize..self.cap {
                self.cells.is_init(j) == (j <= orig_len && j != pos)
            }
            invariant forall j in 0usize..pos {
                self.cells.value(j) == old(self).view()[j as Nat]
            }
            invariant forall j in pos..orig_len {
                self.cells.value(j + 1usize) == old(self).view()[j as Nat]
            }
            decreases pos - idx
        {
            let v = self.ptr.take_at(ghost &mut self.cells, pos - 1usize);
            self.ptr.write_at(ghost &mut self.cells, pos, v);
            pos -= 1usize;
        }
        self.ptr.write_at(ghost &mut self.cells, idx, x);
        self.len = orig_len + 1usize;
    }

    /// Removes and returns the element at `idx < self.len()`, shifting `idx + 1..len` left by one.
    pub fn remove(&mut self, idx: usize) -> (v: T)
        requires idx < self.len()
        ensures v == old(self).view()[idx as Nat]
        ensures self.len() == old(self).len() - 1usize
        ensures self.view() == old(self).view().subrange(0, idx as Nat)
            ++ old(self).view().subrange((idx as Nat) + 1, old(self).len() as Nat)
    {
        let orig_len = self.len;
        let removed = self.ptr.take_at(ghost &mut self.cells, idx);
        let mut pos = idx;
        while pos + 1usize < orig_len
            invariant idx <= pos && pos < orig_len && orig_len <= self.cap
            invariant self.len == orig_len && self.cells.base() == self.ptr.addr()
            invariant self.cells.count() == self.cap && !self.cells.is_frozen()
            invariant forall j in 0usize..self.cap {
                self.cells.is_init(j) == (j < orig_len && j != pos)
            }
            invariant forall j in 0usize..idx {
                self.cells.value(j) == old(self).view()[j as Nat]
            }
            invariant forall j in idx..pos {
                self.cells.value(j) == old(self).view()[(j + 1usize) as Nat]
            }
            invariant forall j in (pos + 1usize)..orig_len {
                self.cells.value(j) == old(self).view()[j as Nat]
            }
            decreases orig_len - pos
        {
            let next_val = self.ptr.take_at(ghost &mut self.cells, pos + 1usize);
            self.ptr.write_at(ghost &mut self.cells, pos, next_val);
            pos += 1usize;
        }
        self.len = orig_len - 1usize;
        removed
    }

    /// Removes and returns the element at `idx < self.len()` in O(1) by moving the last element
    /// into slot `idx`.
    pub fn swap_remove(&mut self, idx: usize) -> (v: T)
        requires idx < self.len()
        ensures v == old(self).view()[idx as Nat]
        ensures self.len() == old(self).len() - 1usize
        ensures idx < self.len() ==> self.view() == old(self).view().subrange(0, self.len() as Nat)
            .set(idx as Nat, old(self).view()[self.len() as Nat])
        ensures idx == self.len() ==> self.view() == old(self).view().subrange(0, self.len() as Nat)
    {
        let last_idx = self.len - 1usize;
        if idx == last_idx {
            self.len = last_idx;
            self.ptr.take_at(ghost &mut self.cells, last_idx)
        } else {
            let last_val = self.ptr.take_at(ghost &mut self.cells, last_idx);
            self.len = last_idx;
            self.ptr.replace_at(ghost &mut self.cells, idx, last_val)
        }
    }

    /// Exchanges elements at indices `i` and `j` in place.
    pub fn swap(&mut self, i: usize, j: usize)
        requires i < self.len() && j < self.len()
        ensures self.view() == old(self).view().swap(i as Nat, j as Nat)
    {
        if i != j {
            let vi = self.ptr.take_at(ghost &mut self.cells, i);
            let vj = self.ptr.replace_at(ghost &mut self.cells, j, vi);
            self.ptr.write_at(ghost &mut self.cells, i, vj);
        }
    }

    /// Shortens `self` to at most `new_len` elements, dropping any removed tail elements.
    pub fn truncate(&mut self, new_len: usize) with T::Drop
        ensures new_len < old(self).len() ==> (
            self.len() == new_len && self.view() == old(self).view().subrange(0, new_len as Nat)
        )
        ensures new_len >= old(self).len() ==> self.view() == old(self).view()
    {
        while self.len > new_len
            invariant self.len <= self.cap && self.cells.init_prefix(self.len)
            invariant self.len <= old(self).len()
            invariant self.view() == old(self).view().subrange(0, self.len as Nat)
            decreases self.len
        {
            self.len -= 1usize;
            drop(self.ptr.take_at(ghost &mut self.cells, self.len));
        }
    }

    /// Drops all elements of `self`, setting `len = 0` while preserving allocated capacity.
    pub fn clear(&mut self) with T::Drop
        ensures self.len() == 0usize && self.view() == Seq::empty()
        ensures self.capacity() == old(self).capacity()
    {
        drop_prefix(self.ptr, ghost &mut self.cells, self.len);
        self.len = 0usize;
    }

    /// Moves all elements of `other` onto the back of `self`, leaving `other` empty.
    pub fn append(&mut self, other: &mut Vec<T>) with Alloc
        ensures self.view() == old(self).view() ++ old(other).view()
        ensures other.len() == 0usize && other.view() == Seq::empty()
    {
        let add_len = other.len;
        if add_len == 0usize {
            return;
        }
        self.reserve(add_len);
        for i in 0usize..add_len
            invariant self.len == old(self).len + i && self.len + (add_len - i) <= self.cap
            invariant self.cells.base() == self.ptr.addr() && self.cells.count() == self.cap
            invariant !self.cells.is_frozen() && self.cells.init_prefix(self.len)
            invariant other.len == add_len && other.cells.base() == other.ptr.addr()
            invariant other.cells.count() == other.cap && !other.cells.is_frozen()
            invariant forall j in 0usize..other.cap { other.cells.is_init(j) == (i <= j && j < add_len) }
            invariant forall j in i..add_len { other.cells.value(j) == old(other).view()[j as Nat] }
            invariant self.view() == old(self).view() ++ old(other).view().subrange(0, i as Nat)
        {
            let v = other.ptr.take_at(ghost &mut other.cells, i);
            self.ptr.write_at(ghost &mut self.cells, self.len, v);
            self.len += 1usize;
        }
        other.len = 0usize;
    }

    /// Runs non-escaping `f` on element `i < self.len()` in place and returns `f`'s exec result `r: R`,
    /// restoring element `i`'s token via `defer` on both normal returns and `ctl` abort exits.
    pub fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(
        &mut self,
        i: usize,
        f: F,
    ) -> (r: R) with E
        requires i < self.len() && f.requires(self.view()[i as Nat])
        ensures self.len() == old(self).len()
        ensures f.ensures(old(self).view()[i as Nat], self.view()[i as Nat], r)
        ensures self.view() == old(self).view().set(i as Nat, self.view()[i as Nat])
        exits self.len() == old(self).len()
        exits f.exits(old(self).view()[i as Nat], self.view()[i as Nat])
        exits self.view() == old(self).view().set(i as Nat, self.view()[i as Nat])
    {
        let ghost mut cell = self.cells.take(i);
        defer { ghost self.cells.put(i, cell); }
        self.ptr.add(i).with_mut(ghost &mut cell, f)
    }

    /// Applies `f` in place to every element `0..self.len()`.
    pub fn update_each<effect E, F: FnMut(&mut T) with E>(&mut self, mut f: F) with E + F::Drop
        requires forall i in 0usize..self.len() { f.requires(self.view()[i as Nat]) }
        ensures self.len() == old(self).len()
        exits self.len() == old(self).len()
    {
        for i in 0usize..self.len
            invariant self.len == old(self).len
            invariant forall j in i..self.len { self.view()[j as Nat] == old(self).view()[j as Nat] }
        {
            self.update(i, |elem| f(elem));
        }
    }

    /// Runs `f` on `&mut [T]` covering all `0..self.len()` elements in place, preserving `len`.
    pub fn update_slice<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        f: F,
    ) -> (r: R) with E
        requires f.requires(*self.as_slice())
        ensures self.len() == old(self).len()
        ensures f.ensures(*old(self).as_slice(), *self.as_slice(), r)
        exits self.len() == old(self).len()
        exits f.exits(*old(self).as_slice(), *self.as_slice())
    {
        let n = self.len;
        let ghost mut prefix = split_init_prefix(&mut self.cells, n);
        defer { ghost join_init_prefix(&mut self.cells, n, prefix); }
        with_mut_slice_raw(self.ptr, ghost &mut prefix, n, f)
    }
}

impl<T: Copy> Vec<T> {
    /// Builds a `Vec<T>` containing `n` copies of `value` (`Vec::filled(n, x)`).
    pub fn filled(n: usize, value: T) -> (v: Vec<T>) with Alloc
        ensures v.len() == n && v.view() == Seq::filled(n as Nat, value)
    {
        let mut v = Vec::with_capacity(n);
        for i in 0usize..n
            invariant v.len() == i && v.capacity() >= n
            invariant v.view() == Seq::filled(i as Nat, value)
        {
            v.push(value.copy());
        }
        v
    }

    /// Copies every element of `other` onto the back of `self` (`T: Copy`, amortized linear time).
    pub fn extend_from_slice(&mut self, other: &[T]) with Alloc
        ensures self.view() == old(self).view() ++ other.view()
    {
        self.reserve(other.len());
        for i in 0usize..other.len()
            invariant self.len == old(self).len + i && self.len + (other.len() - i) <= self.cap
            invariant self.cells.base() == self.ptr.addr() && self.cells.count() == self.cap
            invariant !self.cells.is_frozen() && self.cells.init_prefix(self.len)
            invariant self.view() == old(self).view() ++ other.view().subrange(0, i as Nat)
        {
            self.ptr.write_at(ghost &mut self.cells, self.len, other[i].copy());
            self.len += 1usize;
        }
    }

    /// Resizes `self` in place to `new_len`, truncating or filling new slots with `value`.
    pub fn resize(&mut self, new_len: usize, value: T) with Alloc
        ensures self.len() == new_len
        ensures new_len <= old(self).len() ==> self.view() == old(self).view().subrange(0, new_len as Nat)
        ensures new_len > old(self).len() ==> self.view() == old(self).view()
            ++ Seq::filled((new_len - old(self).len()) as Nat, value)
    {
        if new_len <= self.len {
            self.truncate(new_len);
        } else {
            let add = new_len - self.len;
            self.reserve(add);
            for i in 0usize..add
                invariant self.len == old(self).len + i && self.len + (add - i) <= self.cap
                invariant self.cells.base() == self.ptr.addr() && self.cells.count() == self.cap
                invariant !self.cells.is_frozen() && self.cells.init_prefix(self.len)
                invariant self.view() == old(self).view() ++ Seq::filled(i as Nat, value)
            {
                self.ptr.write_at(ghost &mut self.cells, self.len, value.copy());
                self.len += 1usize;
            }
        }
    }
}

impl<T: Eq> Vec<T> {
    /// Returns `true` iff some element of `self` equals `*x`.
    pub fn contains(&self, x: &T) -> (found: bool)
        ensures found <==> exists i in 0usize..self.len() { self.view()[i as Nat] == *x }
    {
        for i in 0usize..self.len
            invariant forall j in 0usize..i { self.view()[j as Nat] != *x }
        {
            if self.ptr.as_ref_at(ghost &self.cells, i).eq(x) {
                return true;
            }
        }
        false
    }
}

// ---- Consuming iterator `VecIntoIter<T>` ------------------------------------------------------------

/// Owning double-ended exact-size iterator produced by `Vec<T>::into_iter`.
pub struct VecIntoIter<T> {
    ptr: *mut T,
    cap: usize,
    pos: usize,
    end: usize,
    ghost cells: PointsToArray<T>,
    ghost yielded: Seq<T>,
} invariant {
    self.cells.base() == self.ptr.addr()
        && self.cells.count() == self.cap
        && self.pos <= self.end
        && self.end <= self.cap
        && (self.cap as Int) * (size_of::<T>() as Int) <= (isize::MAX as Int)
        && !self.cells.is_frozen()
        && self.yielded.len() == (self.pos as Nat)
        && forall j in 0usize..self.cap { self.cells.is_init(j) == (self.pos <= j && j < self.end) }
}

impl<T> Iterator for VecIntoIter<T> {
    type Item = T;

    ghost fn seen(&self) -> Seq<T> {
        self.yielded
    }

    ghost fn remaining(&self) -> Seq<T> {
        cells_seq_range(&self.cells, self.pos, self.end)
    }

    fn next(&mut self) -> (r: Option<T>) {
        if self.pos == self.end {
            Option::None
        } else {
            let v = self.ptr.take_at(ghost &mut self.cells, self.pos);
            self.pos += 1usize;
            ghost self.yielded = self.yielded.push(v);
            Option::Some(v)
        }
    }
}

/// Ghost helper projecting initialized sub-range `lo..hi` of `cells` into a `Seq<T>`.
pub open(pub) ghost fn cells_seq_range<T>(
    cells: &PointsToArray<T>,
    lo: usize,
    hi: usize,
) -> (s: Seq<T>)
    requires lo <= hi && hi <= cells.count() && forall j in lo..hi { cells.is_init(j) }
    ensures s.len() == ((hi - lo) as Nat)
    ensures forall i in 0usize..hi.wrapping_sub(lo) { s.index_at(i as Nat) == cells.value(lo.wrapping_add(i)) }
    decreases hi - lo
{
    if lo == hi {
        Seq::empty()
    } else {
        Seq::cons(cells.value(lo), cells_seq_range(cells, lo.wrapping_add(1usize), hi))
    }
}

impl<T> DoubleEndedIterator for VecIntoIter<T> {
    fn next_back(&mut self) -> (r: Option<T>) {
        if self.pos == self.end {
            Option::None
        } else {
            self.end -= 1usize;
            Option::Some(self.ptr.take_at(ghost &mut self.cells, self.end))
        }
    }
}

impl<T> ExactSizeIterator for VecIntoIter<T> {
    fn len(&self) -> (n: usize) {
        self.end - self.pos
    }
}

impl<T> Drop for VecIntoIter<T> {
    effect E = Alloc + T::Drop;

    fn drop(self) with Alloc + T::Drop {
        let VecIntoIter { ptr, cap, pos, end, ghost mut cells, ghost yielded: _ } = self;
        for i in pos..end
            invariant forall j in 0usize..cap { cells.is_init(j) == (i <= j && j < end) }
        {
            drop(ptr.take_at(ghost &mut cells, i));
        }
        dealloc_array(ptr, ghost cells, cap);
    }
}

impl<T> IntoIter for Vec<T> {
    type Item = T;
    type IntoIter = VecIntoIter<T>;

    ghost fn items(&self) -> Seq<T> {
        self.view()
    }

    fn into_iter(self) -> (it: VecIntoIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == self.view()
    {
        let Vec { ptr, cap, len, ghost cells } = self;
        VecIntoIter {
            ptr,
            cap,
            pos: 0usize,
            end: len,
            ghost cells,
            ghost yielded: Seq::empty(),
        }
    }
}

// ---- Standard trait implementations (hand-written; no `#[derive]` inside `std`) ---------------------

impl<T> Drop for Vec<T> {
    effect E = Alloc + T::Drop;

    fn drop(self) with Alloc + T::Drop {
        let Vec { ptr, cap, len, ghost mut cells } = self;
        drop_prefix(ptr, ghost &mut cells, len);
        dealloc_array(ptr, ghost cells, cap);
    }
}

impl<T> Default for Vec<T> {
    fn default() -> (v: Vec<T>)
        ensures v.len() == 0usize && v.view() == Seq::empty()
    {
        Vec::new()
    }
}

impl<T: Clone> Clone for Vec<T> {
    effect E = Alloc + T::E + T::Drop;

    fn clone(&self) -> (c: Vec<T>) with Alloc + T::E + T::Drop
        ensures c.view() == self.view()
    {
        let mut out = Vec::with_capacity(self.len);
        for i in 0usize..self.len
            invariant out.len() == i && out.capacity() >= self.len
            invariant out.view() == self.view().subrange(0, i as Nat)
        {
            let elem = self.ptr.as_ref_at(ghost &self.cells, i).clone();
            out.push(elem);
        }
        out
    }
}

impl<T: Eq> Eq for Vec<T> {
    open fn eq(&self, other: &Vec<T>) -> (eq: bool)
        ensures eq <==> (self.view() == other.view())
    {
        self.as_slice().eq(other.as_slice())
    }
    law eq_spec(a, b) by crush([Vec::eq, <[T] as Eq>::eq_spec, Seq::ext]);
}

impl<T: Ord> Ord for Vec<T> {
    open fn cmp(&self, other: &Vec<T>) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
    law cmp_eq(a, b) by crush([Vec::cmp, <[T] as Ord>::cmp_eq]);
    law cmp_antisym(a, b) by crush([Vec::cmp, <[T] as Ord>::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Vec::cmp, <[T] as Ord>::cmp_trans]);
}

impl<T: Hash> Hash for Vec<T> {
    fn hash<H: Hasher>(&self, state: H) -> H {
        self.as_slice().hash(state)
    }
}

impl<T> Deref for Vec<T> {
    type Target = [T];

    fn deref(&self) -> (s: &[T])
        ensures s.len() == self.len() && s.view() == self.view()
    {
        self.as_slice()
    }
}

impl<T> DerefMut for Vec<T> {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(&mut self, f: F) -> (r: R) with E {
        self.update_slice(f)
    }
}

impl<T> Index<usize> for Vec<T> {
    type Output = T;

    open(pub) fn index_ok(&self, idx: usize) -> (ok: bool)
        ensures ok <==> (idx < self.len())
    {
        idx < self.len()
    }

    fn index(&self, idx: usize) -> (r: &T)
        ensures *r == self.view()[idx as Nat]
    {
        self.ptr.as_ref_at(ghost &self.cells, idx)
    }
}

impl<T> IndexMut<usize> for Vec<T> {
    fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(
        &mut self,
        idx: usize,
        f: F,
    ) -> (r: R) with E
        ensures self.len() == old(self).len()
        ensures self.view() == old(self).view().set(idx as Nat, self.view()[idx as Nat])
        exits self.len() == old(self).len()
        exits self.view() == old(self).view().set(idx as Nat, self.view()[idx as Nat])
    {
        Vec::update(self, idx, f)
    }
}

impl<T> Index<Range<usize>> for Vec<T> {
    type Output = [T];

    open(pub) fn index_ok(&self, r: Range<usize>) -> (ok: bool)
        ensures ok <==> (r.start <= r.end && r.end <= self.len())
    {
        r.start <= r.end && r.end <= self.len()
    }

    fn index(&self, r: Range<usize>) -> (s: &[T])
        ensures s.len() == (r.end - r.start)
        ensures s.view() == self.view().subrange(r.start as Nat, r.end as Nat)
    {
        self.as_slice().sub_slice(r.start, r.end)
    }
}

impl<T> IndexMut<Range<usize>> for Vec<T> {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        r: Range<usize>,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        ensures self.view().subrange(0, r.start as Nat) == old(self).view().subrange(0, r.start as Nat)
        ensures self.view().subrange(r.end as Nat, self.len() as Nat)
            == old(self).view().subrange(r.end as Nat, old(self).len() as Nat)
        exits self.len() == old(self).len()
        exits self.view().subrange(0, r.start as Nat) == old(self).view().subrange(0, r.start as Nat)
        exits self.view().subrange(r.end as Nat, self.len() as Nat)
            == old(self).view().subrange(r.end as Nat, old(self).len() as Nat)
    {
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T> Index<RangeFrom<usize>> for Vec<T> {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeFrom<usize>) -> (ok: bool)
        ensures ok <==> (r.start <= self.len())
    {
        r.start <= self.len()
    }

    fn index(&self, r: RangeFrom<usize>) -> (s: &[T])
        ensures s.len() == (self.len() - r.start)
        ensures s.view() == self.view().subrange(r.start as Nat, self.len() as Nat)
    {
        self.as_slice().sub_slice(r.start, self.len())
    }
}

impl<T> IndexMut<RangeFrom<usize>> for Vec<T> {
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
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T> Index<RangeTo<usize>> for Vec<T> {
    type Output = [T];

    open(pub) fn index_ok(&self, r: RangeTo<usize>) -> (ok: bool)
        ensures ok <==> (r.end <= self.len())
    {
        r.end <= self.len()
    }

    fn index(&self, r: RangeTo<usize>) -> (s: &[T])
        ensures s.len() == r.end
        ensures s.view() == self.view().subrange(0, r.end as Nat)
    {
        self.as_slice().sub_slice(0usize, r.end)
    }
}

impl<T> IndexMut<RangeTo<usize>> for Vec<T> {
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
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T> Index<RangeFull> for Vec<T> {
    type Output = [T];

    fn index(&self, _r: RangeFull) -> (s: &[T])
        ensures s.len() == self.len() && s.view() == self.view()
    {
        self.as_slice()
    }
}

impl<T> IndexMut<RangeFull> for Vec<T> {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        _r: RangeFull,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        exits self.len() == old(self).len()
    {
        self.update_slice(f)
    }
}

impl<T> Index<RangeInclusive<usize>> for Vec<T> {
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
        self.as_slice().sub_slice(*r.start(), *r.end() + 1usize)
    }
}

impl<T> IndexMut<RangeInclusive<usize>> for Vec<T> {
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
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

impl<T> Index<RangeToInclusive<usize>> for Vec<T> {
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
        self.as_slice().sub_slice(0usize, r.end + 1usize)
    }
}

impl<T> IndexMut<RangeToInclusive<usize>> for Vec<T> {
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
        self.update_slice(|s| IndexMut::update(s, r, f))
    }
}

// ---- `Vec<T>` specification laws --------------------------------------------------------------------

/// `Vec::new()` has empty view and length `0`.
#[simp]
pub law vec_new_empty<T>()
    ensures Vec::<T>::new().view() == Seq::empty() && Vec::<T>::new().len() == 0usize
    by crush([Vec::new::body]);

/// `v.len()` always equals `v.view().len()`.
#[simp]
pub law vec_len_eq_view_len<T>(v: &Vec<T>)
    ensures (v.len() as Nat) == v.view().len()
    by crush([Vec::len::body]);

/// `v.as_slice().view()` equals `v.view()`.
#[simp]
pub law vec_as_slice_view<T>(v: &Vec<T>)
    ensures v.as_slice().view() == v.view()
    by crush([Vec::as_slice::body]);

/// `v.get(i)` returns `Option::Some(&v[i])` when `i < v.len()`, and `Option::None` otherwise.
pub law vec_get_spec<T>(v: &Vec<T>, i: usize)
    ensures match v.get(i) {
        Option::Some(r) => i < v.len() && *r == v.view()[i as Nat],
        Option::None => i >= v.len(),
    }
    by crush([Vec::get::body]);

/// `Vec::with_capacity(cap)` has empty view for every `Alloc` handler.
pub law vec_with_capacity_empty<T>(cap: usize) with Alloc
    ensures Vec::<T>::with_capacity(cap).view() == Seq::empty()
    by crush([Vec::with_capacity::body]);
