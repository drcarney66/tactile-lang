//! H13b negative oracle: the copy taken by `let b = a` does not see the later write, so the index
//! is out of bounds.
#![oracle(unproved("stale_safe_bounds"))]

use lang::int::{u64, usize};

fn stale() -> (r: u64) {
    let t = [7u64, 8u64];
    let mut a = [5usize];
    let b = a;
    a[0usize] = 0usize;
    t[b[0usize]]
}
