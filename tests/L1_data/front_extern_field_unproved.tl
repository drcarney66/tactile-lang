//! A field of a struct declared in another crate is read by its own name: modelled as the first
//! field, `r.end` was `r.start` and the index below was proved in bounds.
#![oracle(unproved("pick_safe_bounds"))]

use lang::int::{u64, usize};
use lang::range::Range;

fn pick(r: &Range<usize>, xs: &[u64]) -> (v: u64) {
    if r.start < xs.len() {
        xs[r.end]
    } else {
        0u64
    }
}

fn main() -> (r: u64)
    ensures r == 0u64
{
    0u64
}
