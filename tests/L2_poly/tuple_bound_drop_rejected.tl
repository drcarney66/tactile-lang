//! A tuple met every user trait without any `impl`, so its linear element was dropped.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub trait Sink { fn sink(self) -> u32; }
impl<T> Sink for (T,) { fn sink(self) -> u32 { 0u32 } }
fn go<S: Sink + ?Discard>(s: S) -> u32 { s.sink() }
pub fn drops() -> u32 { go((mk(),)) }

fn main() -> u8 { 0u8 }
