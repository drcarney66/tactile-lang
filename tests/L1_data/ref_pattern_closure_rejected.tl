//! A closure's `&` parameter pattern does not own what it binds.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::{u8, u64};

linear struct L { v: u64 }
fn take(l: L) -> u64 { let L { v } = l; v }

pub fn main() -> u8 with trap {
    let l = L { v: 1u64 };
    let g = |&x: &L| take(x);
    let n = g(&l);
    u8::truncate(n + take(l))
}
