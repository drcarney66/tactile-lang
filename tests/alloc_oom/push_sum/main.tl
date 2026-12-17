//! known-answer execution test: 1000 `Vec::push` calls from an empty vector (eight growth
//! steps through `reserve`), then a sum over the elements: `499500 % 251` (exit 10).
use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn main() -> u8 with Alloc + div {
    let mut v: Vec<u64> = Vec::new();
    let mut i: u64 = 0u64;
    while i < 1000u64 {
        v.push(i);
        i += 1u64;
    }
    let mut s: u64 = 0u64;
    let mut k: usize = 0usize;
    while k < v.len() {
        s += v[k];
        k += 1usize;
    }
    u8::truncate(s % 251u64)
}
