//! `&Tok` met `Sink`, whose method takes `self` by value: the token was consumed through a
//! reference and again.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
pub trait Sink { fn sink(self) -> u32; }
impl Sink for Tok { fn sink(self) -> u32 { eat(self) } }
fn go<S: Sink>(s: S) -> u32 { s.sink() }
pub fn f(t: Tok) -> u32 { let a = go(&t); let b = eat(t); 0u32 }
fn main() -> u8 { 0u8 }
