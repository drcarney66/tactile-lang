//! `if let` reads every variant, `ghost` record fields too: the other variant held a linear
//! token and was dropped.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8, usize};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

linear enum E { A { ghost t: Tok }, B { ghost u: Tok } }
pub fn drops(e: E) { if let E::A { ghost t } = e { ghost eat(t); } }
pub fn go() { let e = E::B { ghost u: mk() }; drops(e); }

fn main() -> u8 { 0u8 }
