//! Ghost code makes no value with a linear `ghost` field: nothing would consume it.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

struct H { k: u32, ghost t: Tok }

impl Drop for H {
    fn drop(self) { let H { k: _, ghost t } = self; ghost eat(t); }
}

pub fn f(ghost t: Tok) {
    ghost {
        let h = H { k: 0u32, t: t };
    }
}

fn main() -> u8 { 0u8 }
