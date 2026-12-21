//! Ghost code calls an executable function by value with a token owner it only copies.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

fn taker(h: H) { h.drop() }
pub fn dup(h: H) -> H { ghost { taker(h); } h }

fn main() -> u8 { 0u8 }
