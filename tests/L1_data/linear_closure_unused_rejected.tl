//! A closure that consumes a captured `linear` value, never called, dropped the value.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f() {
    let t = mk();
    let g = move || eat(t);
}

fn main() -> u8 { 0u8 }
