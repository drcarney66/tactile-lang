//! A generic bound `X: Eat<Tok>` was met by an `impl<T> Eat<T>` whose `T: Discard` went unchecked,
//! so the callee dropped a linear value.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
struct S;

trait Eat<T: ?Discard> { fn eat_it(&self, t: T) -> u32; }
impl<T> Eat<T> for S { fn eat_it(&self, t: T) -> u32 { 0u32 } }
fn go<X: Eat<Tok>>(x: &X) -> u32 { x.eat_it(mk()) }
pub fn drops() -> u32 { let s = S; go(&s) }

fn main() -> u8 { 0u8 }
