#![oracle(certified)]
//! H1 (honest twin, provable): asserts and ghost code that only read, including builtin arithmetic
//! on `mut` accumulators, keep their certificate. Every assert here is one the walk can prove.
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
    assert(acc.wrapping_add(0u64) == acc);
    assert(xs.len() == xs.len());
    ghost { let _k = acc.wrapping_add(i as u64); }
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, i)
        invariant spec_sum_prefix(xs, 0usize) == 0u64
        decreases n - i
    {
        assert(i < xs.len());
        assert(acc.wrapping_add(1u64) == acc.wrapping_add(1u64));
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}

pub fn main() -> u8 { 0u8 }
