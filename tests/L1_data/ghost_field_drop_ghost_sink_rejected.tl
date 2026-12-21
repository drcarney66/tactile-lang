//! `Drop::drop` handed `self` to ghost code, which copies it, so nothing consumed the token.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8, usize};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { ghost { drop_h(self); } } }
ghost fn drop_h(ghost h: H) {}
pub fn ok() { let h = H { ghost t: mk() }; }

fn main() -> u8 { 0u8 }
