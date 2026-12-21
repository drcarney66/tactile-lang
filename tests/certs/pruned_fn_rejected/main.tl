//! A function `main` never calls is pruned from the object, but its checks still stand. Here
//! `write_shared` writes through a shared slice, which the model read as leaving `a` unchanged:
//! the overflow branch looked unreachable, and once passed. The write is now refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};

mod other;

fn view(x: &[u64]) -> (r: &[u64])
    ensures r.len() == x.len() && r[0usize] == x[0usize]
{
    x
}

pub fn write_shared(x: u64, y: u64) -> u64 {
    let a: [u64; 2] = [1u64, 2u64];
    let t: &[u64] = view(&a);
    t[0usize] = 9u64;
    if a[0usize] != 1u64 { return x + y; }
    0u64
}

pub fn main() -> u8 { other::zero() }
