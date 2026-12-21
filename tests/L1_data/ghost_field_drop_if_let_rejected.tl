//! A `Drop::drop` that takes apart only one variant leaves the other variant's `ghost`
//! token unconsumed.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8, usize};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

enum E { A { ghost t: Tok }, B { ghost u: Tok } }
impl Drop for E { fn drop(self) { if let E::A { ghost t } = self { ghost eat(t); } } }
pub fn go() { let e = E::B { ghost u: mk() }; }

fn main() -> u8 { 0u8 }
