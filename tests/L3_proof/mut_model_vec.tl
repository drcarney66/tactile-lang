//! A `&mut Vec`: the model carries the pushed element back to the caller, so its contract can say
//! how long the vector became. `main` checks the same facts on the machine.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32, usize};
use std::alloc::vec::Vec;
use std::alloc::alloc::Alloc;

pub open(pub) fn add1(v: &mut Vec<u32>) with Alloc
    requires v.len() < 10usize
    ensures v.len() == old(v).len() + 1usize
{
    v.push(1u32);
}

pub open(pub) fn use_vec() -> (r: usize) with Alloc
    ensures r == 2usize
{
    let mut v: Vec<u32> = Vec::new();
    add1(&mut v);
    add1(&mut v);
    v.len()
}

pub fn main() -> u8 with Alloc {
    if use_vec() != 2usize { return 1u8; }
    let mut v: Vec<u32> = Vec::new();
    add1(&mut v);
    if v.len() != 1usize { return 2u8; }
    0u8
}
