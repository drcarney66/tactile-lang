//! A `linear` value consumed on one branch only was accepted: whether it was consumed on every path
//! was never asked.
#![oracle(check_err("linear-leak"))]

use lang::bool::bool;
use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f(c: bool) -> u32 {
    let t = mk();
    if c { eat(t) } else { 0u32 }
}

fn main() -> u8 { 0u8 }
