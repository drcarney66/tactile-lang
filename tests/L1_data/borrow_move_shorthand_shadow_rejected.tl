//! A shorthand field `S { v }` after a block that declared another `v` moved the block's `v`, so the
//! outer one could be moved twice.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

struct S { v: Vec<u32> }

fn take(v: Vec<u32>) {}

pub fn f(a: Vec<u32>, b: Vec<u32>) -> S {
    let v = a;
    {
        let v = b;
        let n = v.len();
    }
    let s = S { v };
    take(v);
    s
}

fn main() -> u8 { 0u8 }
