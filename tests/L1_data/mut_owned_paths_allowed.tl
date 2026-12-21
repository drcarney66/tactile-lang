//! What a `Box`, `Vec` or `&mut` owns or borrows is written through it, in the program the C back
//! end builds.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64, usize};
use std::alloc::box::Box;
use std::alloc::vec::Vec;

pub struct S { pub n: u64 }
pub struct T(pub u64);
impl S { pub fn set(&mut self) { self.n = 7u64; } }

fn poke(b: &mut Box<S>, v: &mut Box<Vec<u64>>) with Alloc {
    b.n += 1u64;
    v[0usize] = 9u64;
    v.push(1u64);
}

pub fn main() -> u8 with Alloc {
    let mut b: Box<S> = Box::new(S { n: 0u64 });
    b.set();
    let mut t: Box<T> = Box::new(T(0u64));
    t.0 = 3u64;
    let mut v: Vec<u64> = Vec::new();
    v.push(0u64);
    let mut bv: Box<Vec<u64>> = Box::new(v);
    poke(&mut b, &mut bv);
    let mut bb: Box<Box<S>> = Box::new(Box::new(S { n: 1u64 }));
    bb.n = 2u64;
    bb.set();
    (*bb).n += 1u64;
    let mut a = [0u64; 2];
    let r: &mut [u64; 2] = &mut a;
    r[1usize] = 4u64;
    if b.n == 8u64 && t.0 == 3u64 && bv[0usize] == 9u64 && bv.len() == 2usize && bb.n == 8u64 && a[1usize] == 4u64 { 0u8 } else { 1u8 }
}
