//! `*x` on a `Deref` type gives its target.
#![oracle(pass)]

use lang::int::{u8, u64, usize};
use std::alloc::box::Box;
use std::alloc::vec::Vec;

pub fn f(b: &Box<u64>, v: &Vec<u64>) -> (r: u64) {
    let x: u64 = **b;
    let s: &[u64] = &**v;
    if s.len() == 2usize { x } else { 0u64 }
}
