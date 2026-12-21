#![oracle(unproved("proof failed for law `f_safe_sub_1`"))]
//! H5: `d.max(a)` is a method of another crate's type, not `std::cmp::max`.
use lang::int::{u8, u64};
use std::cmp::max;
use elsewhere::D;

pub fn f(d: &D, a: u64) -> u64 {
    let m = d.max(a);
    m - a
}

pub fn g(a: u64, b: u64) -> u64 {
    max(a, b)
}

pub fn main() -> u8 { 0u8 }
