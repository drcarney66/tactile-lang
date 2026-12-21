//! `impl Copy` for a `linear struct` duplicated it.
#![oracle(check_err("copy-linear"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;

linear struct L { n: u32 }
fn eatl(t: L) -> u32 { let L { n } = t; n }
fn two<X: Copy + ?Discard>(x: X) -> (X, X) { (x, x) }

impl Copy for L { fn copy(&self) -> L { L { n: self.n } } }
pub fn dup() -> u32 { let (a, b) = two(L { n: 1u32 }); let p = eatl(a); let q = eatl(b); 0u32 }

fn main() -> u8 { 0u8 }
