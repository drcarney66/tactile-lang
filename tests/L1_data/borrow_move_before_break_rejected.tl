//! A move in a branch that then left its loop with `break` was forgotten after the loop.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) {}

pub fn f(v: Vec<u32>, c: bool) with div {
    loop {
        if c {
            take(v);
            break;
        }
    }
    take(v);
}

fn main() -> u8 { 0u8 }
