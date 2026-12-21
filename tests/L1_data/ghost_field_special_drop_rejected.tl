//! A `Drop` for only some instances leaves the others' linear `ghost` field unconsumed.
#![oracle(check_err("linear-field"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

struct G<T> { x: T, ghost t: Tok }

impl Drop for G<u32> {
    fn drop(self) { let G { x: _, ghost t } = self; ghost eat(t); }
}

pub fn f() { let g = G { x: true, ghost t: Tok { n: 1u32 } }; }

fn main() -> u8 { 0u8 }
