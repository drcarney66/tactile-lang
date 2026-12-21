//! The trait arguments of an `impl` bound `T: Eat<Tok>` were not checked against `impl Eat<u32>`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};

struct Tok { n: u32 }
trait Eat<T> { fn eat(&self, t: T) -> u32; }
struct S;
impl Eat<u32> for S { fn eat(&self, t: u32) -> u32 { t } }
struct Wrap<T> { t: T }
impl<T: Eat<Tok>> Eat<u32> for Wrap<T> { fn eat(&self, b: u32) -> u32 { self.t.eat(Tok { n: b }) } }
fn use_eat<X: Eat<u32>>(x: &X) -> u32 { x.eat(1u32) }

fn main() -> u8 { let w: Wrap<S> = Wrap { t: S }; let a = use_eat(&w); 0u8 }
