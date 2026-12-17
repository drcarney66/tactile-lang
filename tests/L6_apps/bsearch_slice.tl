//! L6_apps: end-to-end application — certified binary search `find`, bignum limb
//! trim `bn_trim`, and in-place sub-slice sort-then-search.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::cmp::Ord;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use std::cmp::View;
use std::spec::perm::is_perm;

/// Certified binary search over a sorted `&[u64]` slice.
///
/// `xs.is_sorted()` is framed automatically at the `'search` loop head.
pub fn find(xs: &[u64], key: u64) -> (r: Option<usize>)
    requires xs.is_sorted()
    ensures match r {
        Option::Some(i) => i < xs.len() && xs[i] == key,
        Option::None => !exists j in 0usize..xs.len() { xs[j] == key },
    }
{
    let mut lo: usize = 0usize;
    let mut hi: usize = xs.len();
    'search: while lo < hi
        invariant bounds: lo <= hi && hi <= xs.len()
        invariant below: forall j in 0usize..lo { xs[j] < key }
        invariant above: forall j in hi..xs.len() { xs[j] > key }
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        match xs[mid].cmp(&key) {
            Ordering::Less => lo = mid + 1usize,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Option::Some(mid),
        }
    }
    Option::None
}

/// Length of bignum limb prefix `a[..n]` with trailing zero limbs removed.
pub fn bn_trim(a: &[u64], n: usize) -> (m: usize)
    requires n <= a.len()
    ensures m <= n && (m == 0usize || a[m - 1usize] != 0u64)
    ensures forall i in m..n { a[i] == 0u64 }
{
    let mut m = n;
    while m != 0usize && a[m - 1usize] == 0u64
        invariant bounded: m <= n
        invariant zeros: forall i in m..n { a[i] == 0u64 }
        decreases m
    {
        m -= 1usize;
    }
    m
}

/// Sorts mutable slice `xs` in place (preserving length intrinsically via `&mut [u64]`) and
/// searches it with certified `find`.
pub fn sort_and_find(xs: &mut [u64], key: u64) -> (r: Option<usize>)
    ensures xs.len() == old(xs).len()
    ensures xs.is_sorted() && is_perm(xs.view(), old(xs).view())
    ensures match r {
        Option::Some(i) => i < xs.len() && xs[i] == key,
        Option::None => !exists j in 0usize..xs.len() { xs[j] == key },
    }
{
    xs.sort();
    find(xs, key)
}

/// Trimming an already-trimmed limb prefix is idempotent.
pub law bn_trim_idempotent(a: &[u64], n: usize)
    requires n <= a.len()
    ensures bn_trim(a, bn_trim(a, n)) == bn_trim(a, n)
    by crush([bn_trim::ensures(a, n), bn_trim::ensures(a, bn_trim(a, n))]);

/// Any element present in a sorted slice is found by `find`.
pub law find_present_index(xs: &[u64], i: usize)
    requires xs.is_sorted() && i < xs.len()
    ensures find(xs, xs[i]).is_some()
    by crush([find::ensures(xs, xs[i])]);

/// End-to-end executable driver exercising `bn_trim`, `find`, and `sort_and_find`.
pub fn main() -> u8 {
    let limbs: [u64; 5usize] = [9u64, 42u64, 0u64, 0u64, 0u64];
    let trimmed = bn_trim(limbs.as_slice(), 5usize);
    let zero_limbs: [u64; 3usize] = [0u64, 0u64, 0u64];
    let trimmed_zero = bn_trim(zero_limbs.as_slice(), 3usize);

    let sorted: [u64; 6usize] = [3u64, 8u64, 15u64, 23u64, 42u64, 99u64];
    let hit = find(sorted.as_slice(), 23u64);
    let miss = find(sorted.as_slice(), 24u64);

    let mut unsorted: [u64; 5usize] = [40u64, 10u64, 50u64, 20u64, 30u64];
    let sorted_hit = unsorted.update_slice(|s: &mut [u64]| -> (r: Option<usize>)
        ensures s.len() == old(s).len()
        ensures s.is_sorted() && is_perm(s.view(), old(s).view())
        ensures match r {
            Option::Some(i) => i < s.len() && s[i] == 30u64,
            Option::None => !exists j in 0usize..s.len() { s[j] == 30u64 },
        }
    {
        sort_and_find(s, 30u64)
    });

    let trim_ok = trimmed == 2usize && trimmed_zero == 0usize;
    let find_ok = hit == Option::Some(3usize) && miss == Option::None;
    let sort_ok = sorted_hit == Option::Some(2usize) && unsorted[0usize] == 10u64 && unsorted[4usize] == 50u64;

    if trim_ok && find_ok && sort_ok {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, find::body, bn_trim::body, sort_and_find::body]);
