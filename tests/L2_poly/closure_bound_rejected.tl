//! A closure met every user trait without any `impl`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
pub trait Sink { fn sink(&self) -> u32; }
fn go<S: Sink>(s: S) -> u32 { s.sink() }
pub fn f() -> u32 { go(|| 1u32) }
fn main() -> u8 { 0u8 }
