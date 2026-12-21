//! `E`'s payload slot has the type of its first one-word variant, `u8`. Another variant's value
//! there must not take that range.
#![oracle(unproved("proof failed for law `read_safe_assert_0`"))]
use lang::int::{u8, u64, usize};

pub enum E { A(u8), B(u64) }

fn read(e: E) -> u64 {
    match e {
        E::A(a) => a as u64,
        E::B(v) => {
            assert(v <= 255u64);
            v
        }
    }
}

pub fn main() -> u8 {
    let r = read(E::B(1000u64));
    if r == 1000u64 { return 0u8; }
    1u8
}
