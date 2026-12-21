//! A `&` made from a `&mut` is shared: nothing may write through it.
#![oracle(rejected)]

use lang::int::{u8, u64};

pub fn main() -> u8 {
    let mut a = 3u64;
    let s: &u64 = &mut a;
    *s = 5u64;
    u8::truncate(a)
}
