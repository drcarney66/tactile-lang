//! First-slice bignum trailing-zero limb trimmer `bn_trim`.
//!
//! Computes the canonical length of little-endian limb slice `a[..n]` by stripping trailing zero
//! limbs, proving both the canonicality postcondition and idempotence from the contract alone.

use lang::int::{u8, u64, usize};

/// Length of `a[..n]` without trailing zero limbs.
pub fn bn_trim(a: &[u64], n: usize) -> (m: usize)
    requires n <= a.len()
    ensures m <= n && (m == 0 || a[m - 1] != 0) && forall i in m..n { a[i] == 0 }
{
    let mut m = n;
    while m != 0usize && a[m - 1usize] == 0u64
        invariant bounded: m <= n
        invariant zeros: forall i in m..n { a[i] == 0 }
        decreases m
    {
        m -= 1usize;
    }
    m
}

/// Trimming an already-trimmed prefix is idempotent, proved purely from `bn_trim`'s contract.
pub law bn_trim_idempotent(a: &[u64], n: usize)
    requires n <= a.len()
    ensures bn_trim(a, bn_trim(a, n)) == bn_trim(a, n)
    by crush;

/// Trimming a slice of all zeros returns `0`.
pub law bn_trim_all_zero(a: &[u64], n: usize)
    requires n <= a.len()
    requires forall i in 0..n { a[i] == 0 }
    ensures bn_trim(a, n) == 0
    by crush;

/// Concrete evaluation on a 4-limb little-endian buffer with two trailing zero limbs.
pub law bn_trim_example()
    ensures bn_trim(&[7u64, 3u64, 0u64, 0u64], 4usize) == 2usize
    by eval([bn_trim::body]);

/// Exercises `bn_trim` on mixed and all-zero limb buffers.
pub fn main() -> u8 {
    let limbs = [7u64, 3u64, 0u64, 0u64];
    let zeros = [0u64, 0u64, 0u64];
    if bn_trim(&limbs, 4usize) == 2usize && bn_trim(&zeros, 3usize) == 0usize {
        0u8
    } else {
        1u8
    }
}

/// Confirms `main` exits with `0u8`.
pub law main_ok()
    ensures main() == 0u8
    by eval([main::body, bn_trim::body]);
