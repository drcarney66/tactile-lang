//! Gate 5 regression (H1): a false loop invariant over a dependency's `#[kernel]` spec, reached
//! through its ghost wrapper, is not left unchecked. The function has no `ensures`, so only a
//! certificate could establish the invariant, and none states it.
#![oracle(unproved("no certificate template covers crate::sum_u32_widened"))]

use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use speclib::empty_prefix as empty;

pub fn sum_u32_widened(xs: &[u32]) -> u64 {
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == empty(xs)
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}

pub fn main() -> u8 { 0u8 }
