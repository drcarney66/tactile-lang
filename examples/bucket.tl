//! In-place bucketing over `&mut Vec<Vec<u32>>` via `IndexMut::update` place sugar.
//!
//! Demonstrates:
//! - `groups[k as usize % n].push(k)` desugaring to
//!   `IndexMut::update(&mut groups, k as usize % n, |g| g.push(k))` without `get_mut`;
//! - `for &k in it: keys` binding copied `u32` elements from `&[u32]` while tracking
//!   `it.remaining().len()` to preserve per-bucket layout room;
//! - lossless `k as usize` widening and labelled loop invariants (`sized`, `room`).

use lang::int::{isize, u8, u32, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::mem::size_of;
use std::slice;

/// Distributes each key `k` in `keys` into bucket `groups[k as usize % groups.len()]` in place.
pub fn bucket(groups: &mut Vec<Vec<u32>>, keys: &[u32]) with Alloc
    requires groups.len() > 0
    ensures groups.len() == old(groups).len()
{
    let n = groups.len();
    for &k in it: keys
        invariant sized: groups.len() == n && n > 0
        invariant room: forall i in 0..n {
            (groups.view()[i].len() + it.remaining().len()) * size_of::<u32>() <= isize::MAX
        }
    {
        groups[k as usize % n].push(k);
    }
}

/// Allocates `n` empty `Vec<u32>` buckets.
pub fn make_buckets(n: usize) -> (groups: Vec<Vec<u32>>) with Alloc
    ensures groups.len() == n
    ensures forall i in 0..n { groups.view()[i].len() == 0 }
{
    let mut groups: Vec<Vec<u32>> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant groups.len() == i && groups.capacity() >= n
        invariant forall j in 0..i { groups.view()[j].len() == 0 }
    {
        groups.push(Vec::new());
    }
    groups
}

/// Exercises `bucket` across 3 buckets on five sample keys.
pub fn main() -> u8 with Alloc {
    let mut groups = make_buckets(3usize);
    let keys = [10u32, 11u32, 12u32, 13u32, 14u32];
    bucket(&mut groups, &keys);
    if groups.len() == 3usize
        && groups[0usize].len() == 1usize
        && groups[1usize].len() == 2usize
        && groups[2usize].len() == 2usize
    {
        0u8
    } else {
        1u8
    }
}
