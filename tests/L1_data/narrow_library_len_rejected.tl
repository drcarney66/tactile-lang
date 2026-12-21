//! A std method's result bound at the wrong type, in a single file. The file alone does not say what
//! `len` returns, and this proved `ensures r == v.len() as u64` of a `u8`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u32, u64};
use std::alloc::vec::Vec;

pub fn f(v: &Vec<u32>) -> (r: u64)
    ensures r == v.len() as u64
{
    let x: u8 = v.len();
    x as u64
}

fn main() -> u8 { 0u8 }
