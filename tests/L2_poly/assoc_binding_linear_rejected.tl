//! A binding met by a linear type dropped the token.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u32, u8, usize};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
pub struct S {}

pub trait Give { type Out: ?Discard; fn give(&self) -> Self::Out; }
impl Give for S { type Out = Tok; fn give(&self) -> Tok { mk() } }
fn go<X: Give<Out = u32>>(x: &X) -> u32 { x.give() }
pub fn drops() -> u32 { let s = S {}; go(&s) }

fn main() -> u8 { 0u8 }
