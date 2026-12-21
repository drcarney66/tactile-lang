#![oracle(unproved("before the loop has no faithful Lean translation"))]
//! H2: the loop certificate's entry state must follow every `let` before the loop. The block below
//! writes `j = 7`, so the invariant `sumPrefix xs 0 = j` is false; skipping the `let` would state it
//! with `j = 0`, which Lean accepts.

use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};

#[kernel("SumSpec.sumList")]
pub ghost fn spec_sum_list(xs: &[u32]) -> u64;

#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

pub fn sum_u32_widened(xs: &[u32]) -> (acc: u64)
    ensures acc == spec_sum_list(xs)
{
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let mut j: u64 = 0u64;
    let _z = { j = 7u64; 0u64 };
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, i)
        invariant spec_sum_prefix(xs, 0usize) == j
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}
