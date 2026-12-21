//! A field of a struct declared later still has its range.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, u64};

pub struct A { pub b: B }
pub struct B { pub v: u8 }

pub fn f() -> (r: u8)
    ensures exists a: A { a.b.v as u64 == 300u64 }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
