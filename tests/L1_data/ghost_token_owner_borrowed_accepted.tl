//! Ghost code reads token owners through references and `ghost` parameters, and moves one out
//! of an `Option`: nothing there consumes a token.
#![oracle(pass)]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

ghost fn peek(ghost h: H) {}
ghost fn apply(f: ghost fn(H) -> (), ghost h: H) { f(h) }
fn look(x: &H) {}
pub fn keep(h: H, o: Option<H>) -> (H, Option<H>) {
    ghost {
        look(&h);
        peek(h);
        apply(peek, h);
        match o { Option::Some(x) => peek(x), Option::None => {} }
    }
    (h, o)
}

fn main() -> u8 { 0u8 }
