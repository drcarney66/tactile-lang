//! A blanket `impl`'s bound was not checked of a tuple: a linear token was duplicated.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub trait Dup<R: ?Discard> { fn dup(self) -> R; }
impl<T: Copy> Dup<(T, T)> for T { fn dup(self) -> (T, T) { (self, self) } }
fn go<S: Dup<((Tok,), (Tok,))> + ?Discard>(s: S) -> ((Tok,), (Tok,)) { s.dup() }
pub fn twice() -> u32 { let ((x,), (y,)) = go((mk(),)); let a = eat(x); let b = eat(y); 0u32 }

fn main() -> u8 { 0u8 }
