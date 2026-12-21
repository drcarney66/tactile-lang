//! `&mut self` methods and writes on what a `Vec` or a `Box` holds, through a `mut` binding or a
//! `&mut` reference, are allowed.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::vec::Vec;

pub struct S { pub n: u64 }

impl S {
    fn bump(&mut self) {
        self.n = self.n.wrapping_add(1u64);
    }
}

fn fill(v: &mut Vec<u64>) with Alloc {
    v.push(2u64);
}

fn poke(b: &mut Box<S>) {
    b.bump();
    (*b).n = (*b).n.wrapping_add(10u64);
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(1u64);
    fill(&mut v);
    let mut b = Box::new(S { n: 0u64 });
    b.bump();
    poke(&mut b);
    let ok = v.len() == 2usize && (*b).n == 12u64;
    if ok { 0u8 } else { 1u8 }
}
