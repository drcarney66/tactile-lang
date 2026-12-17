//! Labelled binary search over a sorted `&[u64]` slice.
//!
//! Demonstrates:
//! - `xs.is_sorted()` from `std::slice`, framed automatically at the `'search` loop head;
//! - labelled loop invariants (`bounds`, `below`, `above`) and explicit termination measure `hi - lo`;
//! - unqualified enum variant patterns (`Less`, `Greater`, `Equal`, `Some`, `None`) resolved
//!   through the scrutinee's enum.

use lang::cmp::Ord;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use std::slice;

/// Binary search over sorted slice `xs` for `key`.
///
/// Every index and arithmetic obligation inside `'search` discharges from `bounds` and `lo < hi`,
/// leaving zero bounds or overflow checks after proof.
pub fn find(xs: &[u64], key: u64) -> (r: Option<usize>)
    requires xs.is_sorted()
    ensures match r {
        Some(i) => i < xs.len() && xs[i] == key,
        None => !exists j in 0..xs.len() { xs[j] == key },
    }
{
    let mut lo: usize = 0usize;
    let mut hi: usize = xs.len();
    'search: while lo < hi
        invariant bounds: lo <= hi && hi <= xs.len()
        invariant below: forall j in 0..lo { xs[j] < key }
        invariant above: forall j in hi..xs.len() { xs[j] > key }
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        match xs[mid].cmp(&key) {
            Less => lo = mid + 1usize,
            Greater => hi = mid,
            Equal => return Option::Some(mid),
        }
    }
    Option::None
}

/// Evaluates `find` on a present key.
pub law find_present()
    ensures find(&[1u64, 4u64, 9u64, 16u64], 9u64) == Option::Some(2usize)
    by eval([find::body]);

/// Evaluates `find` on an absent key.
pub law find_absent()
    ensures find(&[1u64, 4u64, 9u64, 16u64], 7u64) == Option::None
    by eval([find::body]);

/// Exercises `find` on hit and miss queries.
pub fn main() -> u8 {
    let data = [1u64, 4u64, 9u64, 16u64];
    match (find(&data, 9u64), find(&data, 7u64)) {
        (Some(2usize), None) => 0u8,
        _ => 1u8,
    }
}

/// Confirms `main` exits with `0u8`.
pub law main_ok()
    ensures main() == 0u8
    by eval([main::body, find::body]);
