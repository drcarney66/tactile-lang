//! Where one part of a pattern fails, the linear values the other parts would bind are dropped.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) { let Tok { n: _ } = t; }
linear enum E { A, B }
linear struct S { e: E, t: Tok }
pub fn f(s: S) {
    if let S { e: E::A, t } = s { eat(t); }
}

fn main() -> u8 { 0u8 }
