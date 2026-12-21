//! A `continue` while a `linear` value declared in the loop body was live was accepted.
#![oracle(check_err("linear-leak"))]

use lang::bool::bool;
use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f(c: bool) {
    let mut i = 0u32;
    while i < 3u32
        decreases 3u32 - i
    {
        let t = mk();
        i = i + 1u32;
        if c {
            continue;
        }
        let n = eat(t);
    }
}

fn main() -> u8 { 0u8 }
