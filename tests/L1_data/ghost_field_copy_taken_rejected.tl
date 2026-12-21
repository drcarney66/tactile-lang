//! Ghost code copies a value that is not `linear`: it does not take a linear field out of one,
//! which would give a second token.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

struct H { k: u32, ghost t: Tok }

impl Drop for H {
    fn drop(self) { let H { k: _, ghost t } = self; ghost eat(t); }
}

pub fn f() {
    let h = H { k: 0u32, ghost t: Tok { n: 1u32 } };
    ghost {
        let h2 = h;
        let h3 = h;
        let H { k: _, t: a } = h2;
        let H { k: _, t: b } = h3;
        let x = eat(a);
        let y = eat(b);
    }
}

fn main() -> u8 { 0u8 }
