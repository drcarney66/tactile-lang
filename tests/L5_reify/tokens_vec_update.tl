//! L5_reify: linear `PointsToArray` memory tokens (`take` / `put` / `defer` / `TokenIndex` sugar)
//! and nested `Vec<Vec<u32>>` in-place `update`.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::drop::Drop;
use lang::fnops::FnOnce;
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::tok::PointsToArray;
use std::alloc::alloc::{Alloc, alloc_array, dealloc_array, valid_array_layout};
use std::alloc::vec::Vec;
use std::cmp::View;
use std::mem::size_of;
use std::ptr::drop_prefix;

// ---- Direct Linear `PointsToArray<u64>` Buffer ------------------------------------------------------

/// Fixed-capacity heap buffer backed directly by a linear `PointsToArray<u64>` permission token.
pub struct SlotBuf {
    ptr: *mut u64,
    cap: usize,
    len: usize,
    ghost cells: PointsToArray<u64>,
} invariant {
    self.cells.base() == self.ptr.addr()
        && self.cells.count() == self.cap
        && self.len <= self.cap
        && (self.cap as Int) * (size_of::<u64>() as Int) <= (isize::MAX as Int)
        && !self.cells.is_frozen()
        && self.cells.init_prefix(self.len)
}

impl View for SlotBuf {
    ghost type V = Seq<u64>;

    ghost fn view(&self) -> Seq<u64> {
        self.cells.prefix(self.len)
    }
}

impl Drop for SlotBuf {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SlotBuf { ptr, cap, len, ghost mut cells } = self;
        drop_prefix(ptr, ghost &mut cells, len);
        dealloc_array(ptr, ghost cells, cap);
    }
}

impl SlotBuf {
    /// Allocates an uninitialized `SlotBuf` holding room for `cap` elements.
    pub fn with_capacity(cap: usize) -> (b: SlotBuf) with Alloc
        requires valid_array_layout::<u64>(cap)
        ensures b.len() == 0usize && b.capacity() == cap && b.view() == Seq::empty()
    {
        let (ptr, ghost cells) = alloc_array::<u64>(cap);
        SlotBuf { ptr, cap, len: 0usize, ghost cells }
    }

    /// Number of initialized elements.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view().len()
    {
        self.len
    }

    /// Allocated slot capacity.
    pub fn capacity(&self) -> (c: usize)
        ensures self.len() <= c
    {
        self.cap
    }

    /// Pushes `x` into slot `self.len` via `TokenIndex` ghost-place sugar (`ghost &mut self.cells[i]`).
    pub fn push(&mut self, x: u64)
        requires self.len() < self.capacity()
        ensures self.capacity() == old(self).capacity()
        ensures self.view() == old(self).view().push(x)
    {
        self.ptr.add(self.len).write(ghost &mut self.cells[self.len], x);
        self.len += 1usize;
    }

    /// Reads initialized element `i < self.len()`.
    pub fn get(&self, i: usize) -> (v: u64)
        requires i < self.len()
        ensures v == self.view()[i as Nat]
    {
        self.ptr.cast_const().read_at(ghost &self.cells, i)
    }

    /// Runs `f` in place on element `i`, taking and `defer`-restoring its linear `PointsTo<u64>`
    /// token even across `ctl` abort exits.
    pub fn update_at<R, effect E, F: FnOnce(&mut u64) -> R with E>(
        &mut self,
        i: usize,
        f: F,
    ) -> (r: R) with E
        requires i < self.len() && f.requires(self.view()[i as Nat])
        ensures self.len() == old(self).len() && self.capacity() == old(self).capacity()
        ensures f.ensures(old(self).view()[i as Nat], self.view()[i as Nat], r)
        ensures self.view() == old(self).view().set(i as Nat, self.view()[i as Nat])
        exits self.len() == old(self).len() && self.capacity() == old(self).capacity()
        exits f.exits(old(self).view()[i as Nat], self.view()[i as Nat])
        exits self.view() == old(self).view().set(i as Nat, self.view()[i as Nat])
    {
        let ghost mut cell = self.cells.take(i);
        defer { ghost self.cells.put(i, cell); }
        self.ptr.add(i).with_mut(ghost &mut cell, f)
    }
}

// ---- Nested `Vec<Vec<u32>>` In-Place `update` -------------------------------------------------------

/// Distributes `keys` into `groups` via `IndexMut::update` place sugar (`groups[idx].push(k)`).
pub fn bucket(groups: &mut Vec<Vec<u32>>, keys: &[u32]) with Alloc
    requires groups.len() > 0usize
    ensures groups.len() == old(groups).len()
{
    let n = groups.len();
    for &k in it: keys
        invariant sized: groups.len() == n && n > 0usize
        invariant growth: forall j in 0usize..n {
            (groups.view()[j as Nat].len() as Int)
                <= (old(groups).view()[j as Nat].len() as Int) + (it.seen().len() as Int)
        }
    {
        let idx = (k as usize) % n;
        groups[idx].push(k);
    }
}

/// Pops the top element of bucket `idx` via `Vec::update` returning exec `Option<u32>`.
pub fn pop_from_group(groups: &mut Vec<Vec<u32>>, idx: usize) -> (top: Option<u32>)
    requires idx < groups.len()
    ensures groups.len() == old(groups).len()
{
    groups.update(idx, |g| g.pop())
}

/// Exercises `SlotBuf` linear token `take`/`put`/`with_mut` and nested `Vec<Vec<u32>>` `update`.
pub fn main() -> u8 with Alloc {
    let mut buf = SlotBuf::with_capacity(4usize);
    buf.push(10u64);
    buf.push(20u64);
    let doubled = buf.update_at(1usize, |slot: &mut u64| -> (out: u64)
        requires *slot <= 1000u64
        ensures out == *slot && (*slot as Int) == (*old(slot) as Int) * 2
    {
        *slot = *slot * 2u64;
        *slot
    });
    let buf_ok = buf.len() == 2usize && buf.get(0usize) == 10u64 && buf.get(1usize) == 40u64
        && doubled == 40u64;

    let mut groups: Vec<Vec<u32>> = Vec::with_capacity(3usize);
    groups.push(Vec::new());
    groups.push(Vec::new());
    groups.push(Vec::new());

    let keys: [u32; 5usize] = [3u32, 4u32, 6u32, 7u32, 9u32];
    bucket(&mut groups, keys.as_slice());

    let top0 = pop_from_group(&mut groups, 0usize);
    let top1 = pop_from_group(&mut groups, 1usize);
    let top2 = pop_from_group(&mut groups, 2usize);

    let groups_ok = groups.len() == 3usize
        && top0 == Option::Some(9u32)
        && top1 == Option::Some(7u32)
        && top2 == Option::None;

    if buf_ok && groups_ok {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, SlotBuf::with_capacity::body, SlotBuf::len::body, SlotBuf::push::body, SlotBuf::get::body, SlotBuf::update_at::body, bucket::body, pop_from_group::body, SlotBuf::capacity::body]);
