#![oracle(certified)]
//! H1 (honest twin): ghost code that writes nothing does not stop the certificate.
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};

#[kernel("SumSpec.sumList")]
pub ghost fn spec_sum_list(xs: &[u32]) -> u64;

#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

law le_refl_nat(a: Nat)
    ensures a <= a
{ }

ghost fn observe(a: u64, b: usize) -> u64 { a }

pub fn sum_u32_widened(xs: &[u32]) -> (acc: u64)
    ensures acc == spec_sum_list(xs)
{
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, i)
        decreases n - i
    {
        ghost { le_refl_nat(xs.view().len()); }
        ghost { let _k = xs.len(); }
        ghost { let _o = observe(acc, i); }
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
        ghost { le_refl_nat(i as Nat); }
    }
    acc
}

pub fn main() -> u8 { 0u8 }
