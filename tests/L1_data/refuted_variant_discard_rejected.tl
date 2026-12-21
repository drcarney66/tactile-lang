//! `let else` on a variant inside a variant drops the other inner variant's token.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) { let Tok { n: _ } = t; }
linear enum E { A(Tok), B(Tok) }
linear enum W { Full(E), Empty }
pub fn f(w: W) {
    let W::Full(E::A(t)) = w else { return; };
    eat(t);
}

fn main() -> u8 { 0u8 }
