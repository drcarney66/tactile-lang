//! A closure that moves a captured value was accepted where an `Fn` bound is required, which lets
//! the callee call it again and again.
#![oracle(check_err("fn-once"))]

use lang::fnops::Fn;
use lang::int::{u32, u8};
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) {}

fn apply<F: Fn()>(f: F) {
    f();
}

pub fn f(v: Vec<u32>) {
    apply(|| take(v));
}

fn main() -> u8 { 0u8 }
