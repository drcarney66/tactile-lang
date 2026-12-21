//! The last arm of a long `else if` chain is checked: it may not write through `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(r: &S, k: u64) {
    if k == 0u64 {
    } else if k == 1u64 {
    } else if k == 2u64 {
    } else if k == 3u64 {
    } else if k == 4u64 {
    } else if k == 5u64 {
    } else if k == 6u64 {
    } else if k == 7u64 {
    } else if k == 8u64 {
    } else if k == 9u64 {
    } else if k == 10u64 {
    } else if k == 11u64 {
    } else if k == 12u64 {
    } else if k == 13u64 {
    } else if k == 14u64 {
    } else if k == 15u64 {
    } else if k == 16u64 {
    } else if k == 17u64 {
    } else if k == 18u64 {
    } else if k == 19u64 {
    } else if k == 20u64 {
    } else if k == 21u64 {
    } else if k == 22u64 {
    } else if k == 23u64 {
    } else if k == 24u64 {
    } else if k == 25u64 {
    } else if k == 26u64 {
    } else if k == 27u64 {
    } else if k == 28u64 {
    } else if k == 29u64 {
    } else if k == 30u64 {
    } else if k == 31u64 {
    } else if k == 32u64 {
    } else if k == 33u64 {
    } else if k == 34u64 {
    } else if k == 35u64 {
    } else if k == 36u64 {
    } else if k == 37u64 {
    } else if k == 38u64 {
    } else if k == 39u64 {
    } else if k == 40u64 {
    } else if k == 41u64 {
    } else if k == 42u64 {
    } else if k == 43u64 {
    } else if k == 44u64 {
    } else if k == 45u64 {
    } else if k == 46u64 {
    } else if k == 47u64 {
    } else if k == 48u64 {
    } else if k == 49u64 {
    } else if k == 50u64 {
    } else if k == 51u64 {
    } else if k == 52u64 {
    } else if k == 53u64 {
    } else if k == 54u64 {
    } else if k == 55u64 {
    } else if k == 56u64 {
    } else if k == 57u64 {
    } else if k == 58u64 {
    } else if k == 59u64 {
    } else if k == 60u64 {
    } else if k == 61u64 {
    } else if k == 62u64 {
    } else if k == 63u64 {
    } else if k == 64u64 {
    } else if k == 65u64 {
    } else if k == 66u64 {
    } else if k == 67u64 {
    } else if k == 68u64 {
    } else if k == 69u64 {
    } else {
        r.n = 5u64;
    }
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a, 99u64);
    assert(a.n == 0u64);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
