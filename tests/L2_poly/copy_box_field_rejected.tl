//! A `Copy` value is duplicated bit for bit, so a `Box` field would give two owners of one heap
//! cell: the write through `a` would be seen through `b`.
#![oracle(check_err("copy-field"))]

use derive::copy::derive;
use lang::copy::Copy;
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use lang::int::u8;

#[derive(Copy)]
pub struct P { pub v: Box<u8> }

pub fn main() -> u8 with Alloc {
    let mut a = P { v: Box::new(1u8) };
    let b = a;
    *a.v = 2u8;
    let r = *b.v;
    assert r == 1u8;
    r
}
