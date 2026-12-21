//! Assigning over a live `linear` value dropped it.
#![oracle(check_err("linear-overwrite"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f() -> u32 {
    let mut t = mk();
    t = mk();
    eat(t)
}

fn main() -> u8 { 0u8 }
