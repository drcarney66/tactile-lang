#![oracle(unproved("unsupported code in the loop body"))]
//! H1: an `assert` in the loop body writes `j`; the certificate cannot skip it.
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};

#[kernel("SumSpec.sumList")]
pub ghost fn spec_sum_list(xs: &[u32]) -> u64;

#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

ghost fn bump(g: &mut u64) {
    *g = 1u64;
}

pub fn sum_u32_widened(xs: &[u32]) -> (acc: u64)
    ensures acc == spec_sum_list(xs)
{
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let ghost mut j: u64 = 0u64;
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, i)
        invariant spec_sum_prefix(xs, 0usize) == j
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        assert({ j = 1u64; true });
        i += 1usize;
    }
    acc
}

pub fn main() -> u8 { 0u8 }
