//! A function `main` never calls is pruned from the object, but its proofs still stand: `add` can
//! overflow. Pruning must not skip the refusal.
#![oracle(rejected)]

use lang::int::{u8, u64};

mod other;

pub fn add(x: u64, y: u64) -> u64 {
    x + y
}

pub fn main() -> u8 { other::zero() }
