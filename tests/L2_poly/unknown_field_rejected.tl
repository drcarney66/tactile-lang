//! A field of a value whose type is settled only later took whatever type its use wanted, so
//! a `u64` of 300 was returned as a `u8`.
#![oracle(check_err("unknown-receiver"))]

use lang::int::{u8, u64};
use std::default::Default;

struct S {
    n: u64,
}

impl Default for S {
    fn default() -> S { S { n: 300u64 } }
}

fn f() -> u8 {
    let x = Default::default();
    let r: u8 = x.n;
    let y: &S = &x;
    r
}

pub fn main() -> u8 { 0u8 }
