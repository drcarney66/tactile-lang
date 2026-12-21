//! An element of a `Box<&[T]>` is behind a `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

fn poke(b: &mut Box<&[u64]>) {
    b[0usize] = 5u64;
}

pub fn main() -> u8 with Alloc {
    let a = [0u64; 2];
    let sl: &[u64] = &a;
    let mut b: Box<&[u64]> = Box::new(sl);
    poke(&mut b);
    if a[0usize] == 5u64 { 0u8 } else { 1u8 }
}
