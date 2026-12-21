//! A value read from a variable stays what it was when the variable is later written through a
//! reference. The back end once re-read the variable after the write (wrong code).
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

fn bump(x: &mut u64) {
    *x = 100u64;
}

fn read_then_call(seed: u64) -> u64 {
    let mut x: u64 = seed;
    let a = x;
    bump(&mut x);
    a
}

fn read_then_store(seed: u64) -> u64 {
    let mut x: u64 = seed;
    let a = x.wrapping_add(1u64);
    let r = &mut x;
    *r = 100u64;
    a.wrapping_add(0u64)
}

pub fn main() -> u8 {
    if read_then_call(7u64) != 7u64 { return 1u8; }
    if read_then_store(7u64) != 8u64 { return 2u8; }
    0u8
}
