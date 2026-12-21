//! The `T: Copy` of an `impl` parameter that only the trait arguments name went unchecked at a
//! generic bound, so a linear value got two owners.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::copy::Copy;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct S;

trait Dup<T: ?Discard, R: ?Discard> { fn dup(&self, t: T) -> R; }
impl<T: Copy> Dup<T, (T, T)> for S { fn dup(&self, t: T) -> (T, T) { (t, t) } }
fn go<X: Dup<Tok, (Tok, Tok)>>(x: &X) -> (Tok, Tok) { x.dup(mk()) }
pub fn dups() -> u32 { let s = S; let (a, b) = go(&s); let p = eat(a); let q = eat(b); 0u32 }

fn main() -> u8 { 0u8 }
