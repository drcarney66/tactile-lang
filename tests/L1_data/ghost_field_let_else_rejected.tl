//! `let else` drops the variants it does not match, `ghost` record fields too.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8, usize};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
linear enum E { A { ghost t: Tok }, B { ghost u: Tok } }

pub fn drops(e: E) { let E::A { ghost t } = e else { return; }; ghost eat(t); }

fn main() -> u8 { 0u8 }
