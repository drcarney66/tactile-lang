//! A refutable pattern on a tuple drops the whole tuple where the enum in it does not match.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) { let Tok { n: _ } = t; }
linear enum E { A(Tok), B(Tok) }
pub fn f(e: E) {
    let pair = (e, 1u32);
    if let (E::A(t), _) = pair { eat(t); }
}

fn main() -> u8 { 0u8 }
