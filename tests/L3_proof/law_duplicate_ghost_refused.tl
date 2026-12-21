//! The second `S::m` is never elaborated, so its false `ensures` must not pass.
#![oracle(unproved("only one of them is verified"))]

use lang::int::{u8, u16};
use lang::ghost_num::{Nat, Prop};

pub struct S<T> { pub v: T }
impl S<u8> { pub ghost fn m(x: u8) -> (r: Nat) ensures r >= 0 { x as Nat } }
impl S<u16> { pub ghost fn m(x: u16) -> (r: Nat) ensures r == 12345 { x as Nat } }

pub fn main() -> u8 { 0u8 }
