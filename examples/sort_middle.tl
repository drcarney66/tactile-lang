//! In-place sub-slice sort over `&mut Vec<u64>`.
//!
//! Demonstrates:
//! - `(&mut v[a..b]).sort()`, where `&mut v[a..b]` is a second-class `&mut [u64]` sub-slice
//!   desugared through `IndexMut<Range<usize>>::update`;
//! - preservation of the untouched prefix `v.view()[..a]` and suffix `v.view()[b..]`, paired
//!   with sortedness and permutation of the sorted middle slice `v.view()[a..b]`.

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;
use std::slice;
use std::spec::perm::is_perm;
use std::spec::sorted::is_sorted;

/// Sorts `v[a..b]` in place while leaving `v[..a]` and `v[b..]` unchanged.
pub fn sort_middle(v: &mut Vec<u64>, a: usize, b: usize)
    requires a <= b && b <= v.len()
    ensures v.len() == old(v).len()
    ensures v.view()[..a] == old(v).view()[..a] && v.view()[b..] == old(v).view()[b..]
    ensures is_sorted(v.view()[a..b]) && is_perm(v.view()[a..b], old(v).view()[a..b])
{
    (&mut v[a..b]).sort();
}

/// Exercises `sort_middle` on `[9, 5, 2, 8, 1, 0]` over the middle slice `1..5`.
pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::from([9u64, 5u64, 2u64, 8u64, 1u64, 0u64]);
    sort_middle(&mut v, 1usize, 5usize);
    if v.len() == 6usize
        && v[0usize] == 9u64
        && v[1usize] == 1u64
        && v[2usize] == 2u64
        && v[3usize] == 5u64
        && v[4usize] == 8u64
        && v[5usize] == 0u64
    {
        0u8
    } else {
        1u8
    }
}
