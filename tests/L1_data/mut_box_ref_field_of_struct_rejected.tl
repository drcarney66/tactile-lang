//! A `Box<&T>` in a field is no more writable than a `&T` there.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

pub struct S { pub n: u64 }
pub struct W<'a> { pub b: Box<&'a S> }

fn poke(w: &mut W) {
    w.b.n = 5u64;
}

pub fn main() -> u8 with Alloc {
    let s = S { n: 0u64 };
    let mut w = W { b: Box::new(&s) };
    poke(&mut w);
    if s.n == 5u64 { 0u8 } else { 1u8 }
}
