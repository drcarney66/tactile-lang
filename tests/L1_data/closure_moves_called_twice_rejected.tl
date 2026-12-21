//! A closure that moves a captured value could be called twice through a reference to it.
#![oracle(check_err("fn-once"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) {}

pub fn f(v: Vec<u32>) {
    let g = move || take(v);
    let r = &g;
    r();
    r();
}

fn main() -> u8 { 0u8 }
