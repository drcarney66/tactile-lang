//! known-answer execution test: imported `Option<T>` return & match in loop (exit 168).
use lang::int::{u8, u64, usize};
use lang::option::Option;

fn find(a: &[u64], x: u64) -> Option<usize> with div {
    let mut i: usize = 0usize;
    while i < a.len() {
        if a[i] == x {
            return Option::Some(i);
        }
        i += 1usize;
    }
    Option::None
}

pub fn main() -> u8 with div {
    let a: [u64; 5usize] = [7u64, 8u64, 9u64, 8u64, 6u64];
    let mut s: u64 = 0u64;
    let mut k: u64 = 5u64;
    while k < 11u64 {
        match find(a.as_slice(), k) {
            Option::Some(i) => { s = s * 7u64 + (i as u64) + 1u64; }
            Option::None => { s = s * 7u64; }
        }
        k += 1u64;
    }
    u8::truncate(s % 251u64)
}
