//! The write-back of `&mut a[..]` elaborates the index again, so the proof counted `n` twice and
//! `n == 2` was proven. The program runs the index once.
#![oracle(rejected)]

use lang::int::{u8, u64, usize};

fn set(p: &mut u64) { *p = 7u64; }

pub fn main() -> u8 {
    let mut n = 0u8;
    let mut a = [1u64];
    set(&mut a[{ n = n.wrapping_add(1u8); 0usize }]);
    assert n == 2u8;
    n
}
