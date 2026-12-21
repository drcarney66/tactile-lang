#![oracle(unproved("no certificate template covers crate::sum_u32_widened"))]
//! H1: an `ensures` conjunct naming a `#[kernel]` spec was assumed as its own hypothesis, so this
//! false contract (the sum is not the empty prefix sum) passed. It needs a certificate theorem.

use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};

#[kernel("SumSpec.sumList")]
pub ghost fn spec_sum_list(xs: &[u32]) -> u64;

#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

pub fn sum_u32_widened(xs: &[u32]) -> (acc: u64)
    ensures acc == spec_sum_prefix(xs, 0usize)
{
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, i)
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}
