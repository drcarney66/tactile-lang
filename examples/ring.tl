//! Fixed-capacity power-of-two ring buffer with struct invariant and ghost `View`.
//!
//! Demonstrates:
//! - private struct fields with a module-scoped `invariant { .. }` unpacked/re-packed at
//!   module boundaries;
//! - ghost field `ghost items: Seq<T>` and `impl<T: Copy> View for Ring<T>`;
//! - `self.buf[i] = x` place sugar desugaring through `IndexMut::update`;
//! - bitmask wraparound `(self.head + self.len) & (self.buf.len() - 1usize)` justified by
//!   `self.buf.len().is_power_of_two()`.

use lang::bool::bool;
use lang::copy::Copy;
use lang::int::{isize, u8, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::num;

/// Fixed-capacity circular FIFO queue backed by a power-of-two `Vec<T>` buffer.
pub struct Ring<T: Copy> {
    buf: Vec<T>,
    head: usize,
    len: usize,
    ghost items: Seq<T>,
} invariant {
    self.buf.len().is_power_of_two()
        && self.buf.len() <= isize::MAX
        && self.head < self.buf.len()
        && self.len <= self.buf.len()
        && self.items.len() == self.len
        && forall i in 0..self.len {
            self.items[i] == self.buf.view()[(self.head + i) % self.buf.len()]
        }
}

impl<T: Copy> View for Ring<T> {
    ghost type V = Seq<T>;

    ghost fn view(&self) -> Seq<T> {
        self.items
    }
}

impl<T: Copy> Ring<T> {
    /// Ghost buffer capacity (fixed at construction).
    pub ghost fn capacity(&self) -> usize {
        self.buf.len()
    }

    /// Allocates an empty ring buffer with power-of-two capacity `cap`, initialized with `fill`.
    pub fn new(cap: usize, fill: T) -> (r: Ring<T>) with Alloc
        requires cap.is_power_of_two()
        ensures r.capacity() == cap && r.view() == Seq::empty()
    {
        Ring {
            buf: Vec::filled(cap, fill),
            head: 0usize,
            len: 0usize,
            ghost items: Seq::empty(),
        }
    }

    /// Number of queued elements currently in `self`.
    pub fn len(&self) -> (n: usize)
        ensures n == self.view().len()
    {
        self.len
    }

    /// Whether `self` holds zero elements.
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.view().len() == 0)
    {
        self.len == 0usize
    }

    /// Pushes `x` onto the back of the ring if space remains, returning `true` on success.
    ///
    /// Index calculation uses a single bitmask against `cap - 1` with no bounds check after proof.
    pub fn push(&mut self, x: T) -> (ok: bool)
        ensures ok == (old(self).view().len() < old(self).capacity())
        ensures self.view() == if ok { old(self).view().push(x) } else { old(self).view() }
        ensures self.capacity() == old(self).capacity()
    {
        if self.len == self.buf.len() {
            return false;
        }
        let i = (self.head + self.len) & (self.buf.len() - 1usize);
        self.buf[i] = x;
        self.len += 1usize;
        ghost self.items = self.items.push(x);
        true
    }

    /// Pops and returns the oldest element at the front of the ring, or `None` when empty.
    pub fn pop(&mut self) -> (r: Option<T>)
        ensures match r {
            Some(x) => old(self).view().len() > 0
                && x == old(self).view()[0]
                && self.view() == old(self).view()[1..],
            None => old(self).view().len() == 0 && self.view() == Seq::empty(),
        }
        ensures self.capacity() == old(self).capacity()
    {
        if self.len == 0usize {
            return Option::None;
        }
        let x = self.buf[self.head].copy();
        self.head = (self.head + 1usize) & (self.buf.len() - 1usize);
        self.len -= 1usize;
        ghost self.items = self.items[1..];
        Option::Some(x)
    }
}

/// Exercises wraparound `push` and `pop` on a 4-slot `Ring<u64>`.
pub fn main() -> u8 with Alloc {
    let mut ring = Ring::new(4usize, 0u64);
    let ok1 = ring.push(10u64);
    let ok2 = ring.push(20u64);
    let ok3 = ring.push(30u64);
    let first = ring.pop();
    let ok4 = ring.push(40u64);
    let ok5 = ring.push(50u64);
    let full = ring.push(60u64);
    let second = ring.pop();
    if ok1 && ok2 && ok3 && ok4 && ok5 && !full {
        match (first, second) {
            (Some(10u64), Some(20u64)) => 0u8,
            _ => 1u8,
        }
    } else {
        1u8
    }
}
