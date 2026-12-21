//! A binder of a qualified-path type has no stated range, so it is refused.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, u64};

pub trait Tr { type Out; }
pub struct S { pub v: u8 }
impl Tr for S { type Out = u8; }

pub fn f(n: u64) -> (r: u8)
    requires n == 300u64
    ensures exists x: <S as Tr>::Out { x as u64 == 300u64 }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
