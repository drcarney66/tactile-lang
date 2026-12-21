//! A block value may be a copy, so it is not borrowed `&mut`.
#![oracle(check_err("borrow-mut-temporary"))]

use lang::int::{u8, u64};
use lang::copy::Copy;

#[derive(Copy)]
pub struct S { pub n: u64 }
fn set(s: &mut S) { s.n = 5u64; }

fn poke(r: &S) {
    set(&mut { *r });
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
