//! `#[derive(Copy)]` on a `linear struct` duplicated it.
#![oracle(check_err("copy-linear"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;
use lang::cmp::Eq;
use derive::copy::derive;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
fn two<X: Copy + ?Discard>(x: X) -> (X, X) { (x, x) }

#[derive(Copy)]
linear struct L { n: u32 }
fn eatl(t: L) -> u32 { let L { n } = t; n }
pub fn dup() -> u32 { let (a, b) = two(L { n: 1u32 }); let p = eatl(a); let q = eatl(b); 0u32 }

fn main() -> u8 { 0u8 }
