//! A struct pattern matched against a reference binds a `ghost` field by value, not as a
//! reference: it still cannot take the field out.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::{u8, u64};

linear ghost struct Tok { n: Nat }
ghost fn eat(t: Tok) { let Tok { n } = t; }

linear struct P { ghost tok: Tok, v: u64 }

fn g(P { ghost tok, v: _ }: &P) {
    ghost { eat(tok); }
}

pub fn main() -> u8 { 0u8 }
