//! `S::Out` is `W`, not the global `Out`.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, u16};

pub struct Out { pub v: u8 }
pub struct W { pub v: u16 }
pub trait Tr { type Out; }
pub struct S { pub v: u8 }
impl Tr for S { type Out = W; }

pub fn f() -> (r: u8)
    ensures forall x: S::Out { x.v <= 255u16 }
{
    0u8
}

pub fn main() -> u8 {
    0u8
}
