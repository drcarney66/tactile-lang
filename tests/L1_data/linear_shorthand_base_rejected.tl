//! `..old` with a shorthand override dropped the linear field of `old`.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

linear struct Two { tok: Tok, k: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

fn done(t: Two) -> u32 { let Two { tok, k } = t; eat(tok).wrapping_add(k) }

pub fn f() -> u32 {
    let old = Two { tok: Tok { n: 1u32 }, k: 1u32 };
    let tok = Tok { n: 2u32 };
    let new = Two { tok, ..old };
    done(new)
}

fn main() -> u8 { 0u8 }
