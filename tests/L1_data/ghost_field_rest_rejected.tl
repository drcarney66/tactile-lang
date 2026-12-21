//! A pattern that does not name a linear `ghost` field drops it.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

struct H { k: u32, ghost t: Tok }

impl Drop for H {
    fn drop(self) { let H { k: _, ghost t } = self; ghost eat(t); }
}

pub fn f() -> u32 {
    let h = H { k: 7u32, ghost t: Tok { n: 1u32 } };
    let H { k, .. } = h;
    k
}

fn main() -> u8 { 0u8 }
