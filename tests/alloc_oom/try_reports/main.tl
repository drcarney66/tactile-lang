//! known-answer execution test: the `try_*` variants report a size that does not fit through
//! their return value and leave the vector usable: `1 + 2 + 4 + 8 + 16` (exit 31).
use lang::int::{u8, u64, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn main() -> u8 with Alloc + div {
    let mut r: u8 = 0u8;
    let mut v: Vec<u64> = Vec::new();
    v.push(1u64);
    // len + additional overflows usize.
    match v.try_reserve(18446744073709551615usize) {
        Option::Some(_) => { r += 100u8; }
        Option::None => { r += 1u8; }
    }
    // (len + additional) * 8 exceeds isize::MAX.
    match v.try_reserve(1152921504606846976usize) {
        Option::Some(_) => { r += 100u8; }
        Option::None => { r += 2u8; }
    }
    match v.try_reserve(100usize) {
        Option::Some(_) => { r += 4u8; }
        Option::None => { r += 100u8; }
    }
    // (2^61 + 1) * 8 wraps to 8.
    match Vec::<u64>::try_with_capacity(2305843009213693953usize) {
        Option::Some(_) => { r += 100u8; }
        Option::None => { r += 8u8; }
    }
    if v.capacity() >= 101usize && v[0usize] == 1u64 {
        r += 16u8;
    }
    r
}
