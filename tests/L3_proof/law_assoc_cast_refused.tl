//! A cast to `S::Out` (a `u8`) is not a cast to the global `Out`.
#![oracle(check_err("invalid-cast"))]

use lang::int::{u8, u16};

pub type Out = u16;
pub trait Tr { type Out; }
pub struct S { pub v: u8 }
impl Tr for S { type Out = u8; }

pub law bad(x: u16)
    requires x == 300u16
    ensures (x as S::Out) as u16 == 300u16 {}

pub fn main() -> u8 { 0u8 }
