//! `v[0].push(x)` keeps the length of `v`. The model took the pushed list for all of `v` and
//! proved `f() == 3`, where `f` returns 1.
#![oracle(unproved("unmodeled &mut mutation in Core0 functional model"))]

use lang::int::{u64, u8};
use std::alloc::vec::Vec;

pub fn f() -> (r: u64) with Alloc
    ensures r == 3u64
{
    let mut a: Vec<u64> = Vec::new();
    a.push(10u64);
    a.push(20u64);
    let mut v: Vec<Vec<u64>> = Vec::new();
    v.push(a);
    v[0usize].push(30u64);
    v.len() as u64
}

pub fn main() -> u8 with Alloc {
    if f() == 3u64 { 0u8 } else { 1u8 }
}
