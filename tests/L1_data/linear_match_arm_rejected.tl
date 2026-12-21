//! A `linear` value consumed in one `match` arm only was accepted.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f(x: u32) -> u32 {
    let t = mk();
    match x {
        0u32 => eat(t),
        _ => 0u32,
    }
}

fn main() -> u8 { 0u8 }
