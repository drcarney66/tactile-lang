//! A closure that moves a captured value was accepted where std's `update_each` takes an `FnMut`,
//! so the second element moved the value again.
#![oracle(check_err("fn-once"))]

use lang::int::{u32, u8};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) {}

pub fn f(v: Vec<u32>, m: &mut Vec<u32>) {
    m.update_each(|x| { take(v); });
}

fn main() -> u8 { 0u8 }
