//! A `Copy` type cannot hold a linear `ghost` field: each copy was a second token.
#![oracle(check_err("copy-linear"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

linear struct P { ghost t: Tok }
impl Copy for P { fn copy(&self) -> P { P { ghost t: mk() } } }
fn two<X: Copy + ?Discard>(x: X) -> (X, X) { (x, x) }
pub fn dup() { let (a, b) = two(P { ghost t: mk() }); let P { ghost t } = a; ghost eat(t); let P { ghost t: u } = b; ghost eat(u); }

fn main() -> u8 { 0u8 }
