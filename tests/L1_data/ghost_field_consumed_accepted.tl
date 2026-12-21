//! A linear `ghost` field consumed by a `Drop` for every instance, read in ghost code by
//! reference, and snapshotted by ghost code.
#![oracle(faithful)]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

struct H<T> { k: u32, x: T, ghost t: Tok }

impl<T> Drop for H<T> {
    fn drop(self) {
        let H { k: _, x: _, ghost t } = self;
        ghost eat(t);
    }
}

pub fn f() -> u32 {
    let h = H { k: 3u32, x: true, ghost t: Tok { n: 1u32 } };
    let ghost before = h;
    ghost {
        let r = &h.t;
        let n = r.n;
    }
    h.k
}

fn main() -> u8 { if f() == 3u32 { 0u8 } else { 1u8 } }
