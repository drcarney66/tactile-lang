//! `a::T` is the module's `T`, not the root's: `x.v` is a `u16`.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, u16, u64};

pub struct T { pub v: u8 }

pub mod a {
    use lang::int::u16;
    pub struct T { pub v: u16 }
}

pub fn f() -> (r: u8)
    ensures forall x: a::T { x.v as u64 < 256u64 }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
