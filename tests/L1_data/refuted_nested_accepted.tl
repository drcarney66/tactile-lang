//! Refutable patterns that drop nothing linear where they fail.
#![oracle(pass)]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) { let Tok { n: _ } = t; }
linear enum E { A(Tok), N }
linear struct S { e: E, n: u32 }
pub fn one(e: E) {
    let pair = (e, 1u32);
    if let (E::A(t), _) = pair { eat(t); }
}
pub fn two(s: S) {
    if let S { e: E::A(t), n } = s { eat(t); }
}

fn main() -> u8 { 0u8 }
