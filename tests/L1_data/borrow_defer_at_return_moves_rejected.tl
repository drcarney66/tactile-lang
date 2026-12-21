//! A `defer` was checked where its block ends and not at an early `return`, where it also runs, so
//! it could move a value already moved on that path.
#![oracle(check_err("use-after-move"))]

use lang::bool::bool;
use lang::int::{u32, u8};
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) {}

pub fn f(c: bool, v: Vec<u32>) {
    defer { take(v); }
    if c {
        take(v);
        return;
    }
}

fn main() -> u8 { 0u8 }
