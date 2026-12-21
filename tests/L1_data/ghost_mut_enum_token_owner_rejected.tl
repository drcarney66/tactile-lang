//! A ghost binding of an enum that holds a token owner holds a copy, so it may not be `mut`.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

enum E { A(H), B }
pub fn dup(e: E) -> E { ghost { let mut g = e; g = E::B; } e }

fn main() -> u8 { 0u8 }
