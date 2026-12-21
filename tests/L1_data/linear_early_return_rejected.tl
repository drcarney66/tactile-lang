//! An early `return` while a `linear` value was live was accepted.
#![oracle(check_err("linear-leak"))]

use lang::bool::bool;
use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f(c: bool) -> u32 {
    let t = mk();
    if c {
        return 0u32;
    }
    eat(t)
}

fn main() -> u8 { 0u8 }
