//! Ghost code copies an enum that holds a token owner, so passing it on consumes the token.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

enum E { A(H), B }
fn sink(e: E) {}
pub fn dup(h: H) -> H { ghost { sink(E::A(h)); } h }

fn main() -> u8 { 0u8 }
