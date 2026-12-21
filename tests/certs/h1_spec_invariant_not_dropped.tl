#![oracle(unproved("no certificate template covers crate::sum_u32_widened"))]
//! H1: a loop `invariant` naming a `#[kernel]` spec was dropped from the obligations, so this false
//! invariant passed in a function whose `ensures` is trivially true.

use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};

#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

pub fn sum_u32_widened(xs: &[u32]) -> (acc: u64)
    ensures acc >= 0u64
{
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, 0usize)
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}
