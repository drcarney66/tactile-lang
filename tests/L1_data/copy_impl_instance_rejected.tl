//! `impl Copy for W<u32>` says nothing about `W<Vec<u32>>`, which is moved. Every instance read as
//! `Copy`, so a heap buffer could be named twice under proofs that assume values.
#![oracle(check_err("use-after-move"))]

use lang::copy::Copy;
use lang::int::u32;
use std::alloc::vec::Vec;

struct W<T> { x: T }
impl Copy for W<u32> {}

fn take(t: W<Vec<u32>>) {}

pub fn f(t: W<Vec<u32>>) { take(t); take(t); }

fn main() -> u8 { 0u8 }
