//! `S::Out` is `u16`, not the global `Out`.
#![oracle(unproved("unsupported path in a specification: S::Out"))]

use lang::int::{u8, u16};
use lang::ghost_num::{Nat, Prop};

pub type Out = u8;
pub trait Tr { type Out; }
pub struct S { pub v: u8 }
impl Tr for S { type Out = u16; }

pub law bad(x: (S::Out, u8)) ensures x.0 < 256 {}

pub fn main() -> u8 {
    0u8
}
