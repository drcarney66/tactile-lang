//! A `for` over `linear` values that stopped early dropped the ones it had not reached.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f() {
    let a = [mk(), mk()];
    for t in a {
        let n = eat(t);
        break;
    }
}

fn main() -> u8 { 0u8 }
