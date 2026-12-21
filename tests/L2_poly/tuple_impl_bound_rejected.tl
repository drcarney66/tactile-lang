//! The `T: Copy` of an `impl` for a tuple was not checked: a linear token was duplicated.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::copy::Copy;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub trait Dup<R: ?Discard> { fn dup(self) -> R; }
impl<T: Copy> Dup<(T, T)> for (T,) { fn dup(self) -> (T, T) { let (a,) = self; (a, a) } }
fn go<S: Dup<(Tok, Tok)> + ?Discard>(s: S) -> (Tok, Tok) { s.dup() }
pub fn twice() -> u32 { let (x, y) = go((mk(),)); let a = eat(x); let b = eat(y); 0u32 }

fn main() -> u8 { 0u8 }
