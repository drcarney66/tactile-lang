//! A pattern that named one field twice gave its value two owners: `bump` rewrote the buffer
//! through one of them while the proof read the old value through the other.
#![oracle(check_err("duplicate-field"))]

use lang::int::{u32, u8, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct W { pub v: Vec<u32> }

fn bump(v: Vec<u32>) -> (r: Vec<u32>) with Alloc {
    let mut m = v;
    m.truncate(0usize);
    m.push(2u32);
    m
}

pub fn stale() -> usize with Alloc {
    let mut q: Vec<u32> = Vec::new();
    q.push(1u32);
    let W { v: a, v: b } = W { v: q };
    let kept = bump(a);
    b.len().wrapping_add(kept.len())
}

fn main() -> u8 { 0u8 }
