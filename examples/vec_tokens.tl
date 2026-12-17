//! Contiguous growable vector over raw pointers `*mut T` and linear `PointsToArray<T>` tokens.
//!
//! Demonstrates:
//! - private fields `ptr: *mut T`, `cap: usize`, `len: usize`, `ghost cells: PointsToArray<T>`
//!   governed by a struct invariant;
//! - `push` writing through `self.ptr.add(self.len).write(ghost &mut self.cells[self.len], x)`
//!   (ghost index place sugar: `take`, `defer put`, call) with zero `unsafe` blocks;
//! - `update` extracting element `i`'s linear cell token, restoring it via `defer` on both normal
//!   returns and `ctl` abort exits, and returning exec `(r: R)`;
//! - `impl<T> Drop for Vec<T>` declaring `effect E = Alloc + T::Drop` and consuming `cells`.

use lang::drop::Drop;
use lang::fnops::FnOnce;
use lang::int::{isize, u8, u64, usize};
use lang::option::Option;
use lang::ptr::dangling_mut;
use lang::seq::Seq;
use lang::tok::PointsToArray;
use std::alloc::alloc::{Alloc, alloc_array, dealloc_array};
use std::cmp::View;
use std::mem::{replace, size_of};
use std::ptr::drop_prefix;

/// Growable heap array owning `cap` contiguous slots via linear ghost token `PointsToArray<T>`.
pub struct Vec<T> {
    ptr: *mut T,
    cap: usize,
    len: usize,
    ghost cells: PointsToArray<T>,
} invariant {
    self.cells.base() == self.ptr.addr()
        && self.cells.count() == self.cap
        && self.len <= self.cap
        && self.cap * size_of::<T>() <= isize::MAX
        && !self.cells.is_frozen()
        && self.cells.init_prefix(self.len)
}

impl<T> View for Vec<T> {
    ghost type V = Seq<T>;

    ghost fn view(&self) -> Seq<T> {
        self.cells.prefix(self.len)
    }
}

impl<T> Vec<T> {
    /// Creates an empty vector without allocating.
    pub fn new() -> (v: Vec<T>)
        ensures v.len() == 0 && v.capacity() == 0 && v.view() == Seq::empty()
    {
        let ptr = dangling_mut::<T>();
        Vec {
            ptr,
            cap: 0usize,
            len: 0usize,
            ghost cells: PointsToArray::empty(ptr.addr()),
        }
    }

    /// Number of initialized elements in `self`.
    pub fn len(&self) -> (n: usize)
        ensures n == self.view().len()
    {
        self.len
    }

    /// Current allocated slot capacity of `self`.
    pub fn capacity(&self) -> (c: usize)
        ensures self.len() <= c
    {
        self.cap
    }

    /// Borrows initialized element `i`, or returns `None` if out of bounds.
    pub fn get(&self, i: usize) -> (r: Option<&T>)
        ensures match r {
            Some(v) => i < self.len() && *v == self.view()[i],
            None => i >= self.len(),
        }
    {
        if i < self.len {
            Option::Some(self.ptr.as_ref_at(ghost &self.cells, i))
        } else {
            Option::None
        }
    }

    /// Doubles capacity (or allocates room for at least `self.len + 1`), moving initialized slots.
    fn grow(&mut self) with Alloc
        requires self.invariant()
        requires (self.len + 1) * size_of::<T>() <= isize::MAX
        requires self.len + 1 <= usize::MAX
        ensures self.invariant()
        ensures self.view() == old(self).view() && self.len < self.cap
    {
        let needed = self.len + 1usize;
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
        let (new_ptr, ghost mut new_cells) = alloc_array::<T>(new_cap);
        self.ptr.move_nonoverlapping(ghost &mut self.cells, ghost &mut new_cells, new_ptr, self.len);
        let old_ptr = self.ptr;
        let old_cap = self.cap;
        let ghost old_cells = replace(&mut self.cells, new_cells);
        self.ptr = new_ptr;
        self.cap = new_cap;
        dealloc_array(old_ptr, ghost old_cells, old_cap);
    }

    /// Appends `x`, doubling capacity on growth.
    ///
    /// Fast path writes directly to `self.ptr.add(self.len)` with no runtime check after proof.
    pub fn push(&mut self, x: T) with Alloc
        requires (self.len() + 1) * size_of::<T>() <= isize::MAX
        requires self.len() + 1 <= usize::MAX
        ensures self.view() == old(self).view().push(x)
    {
        if self.len == self.cap {
            self.grow();
        }
        self.ptr.add(self.len).write(ghost &mut self.cells[self.len], x);
        self.len += 1usize;
    }

    /// Runs `f` on element `i` in place and returns `f`'s exec result `r`, restoring element `i`'s
    /// linear token via `defer` on both normal returns and `ctl` abort exits.
    pub fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(&mut self, i: usize, f: F) -> (r: R) with E
        requires i < self.len() && f.requires(self.view()[i])
        ensures self.len() == old(self).len()
        ensures f.ensures(old(self).view()[i], self.view()[i], r)
        ensures self.view() == old(self).view().set(i, self.view()[i])
        exits self.len() == old(self).len()
        exits f.exits(old(self).view()[i], self.view()[i])
        exits self.view() == old(self).view().set(i, self.view()[i])
    {
        let ghost mut cell = self.cells.take(i);
        defer { ghost self.cells.put(i, cell); }
        self.ptr.add(i).with_mut(ghost &mut cell, f)
    }
}

impl<T> Drop for Vec<T> {
    effect E = Alloc + T::Drop;

    fn drop(self) with Alloc + T::Drop {
        let Vec { ptr, cap, len, ghost mut cells } = self;
        drop_prefix(ptr, ghost &mut cells, len);
        dealloc_array(ptr, ghost cells, cap);
    }
}

/// Exercises `Vec::new`, `push`, in-place `update`, `get`, and automatic `Drop`.
pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(10u64);
    v.push(20u64);
    let prev = v.update(1usize, |x: &mut u64| -> (old_val: u64)
        requires *x <= u64::MAX - 5
        ensures old_val == *old(x) && *x == *old(x) + 5
    {
        let old_val = *x;
        *x = old_val + 5u64;
        old_val
    });
    match (prev, v.get(0usize), v.get(1usize)) {
        (20u64, Some(a), Some(b)) => if *a == 10u64 && *b == 25u64 { 0u8 } else { 1u8 },
        _ => 1u8,
    }
}
