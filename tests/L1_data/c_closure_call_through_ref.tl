//! A closure is called through a reference to it, both a `&F` parameter and a `&` local.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn apply<F: Fn(u64) -> u64>(f: &F) -> u64 { f(1u64) }

fn read(s: &S) -> u64 {
    let f = || s.n;
    let z = &f;
    z()
}

pub fn main() -> u8 {
    let k = 40u64;
    let g = |x: u64| x.wrapping_add(k);
    let a = S { n: 5u64 };
    if apply(&g) == 41u64 && read(&a) == 5u64 { 0u8 } else { 1u8 }
}
