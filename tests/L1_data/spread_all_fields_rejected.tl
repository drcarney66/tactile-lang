//! `..t` with every field written still moved `t`: a linear `t` was dropped unconsumed.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8, usize};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn drops() { let t = mk(); let t2 = Tok { n: 2u32, ..t }; let a = eat(t2); }

fn main() -> u8 { 0u8 }
