//! A handler arm writes through the `&mut` parameters of the operation it handles.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

effect Fill { fn fill(out: &mut S, slot: &mut u64, other: &mut S); }

fn run(x: &mut S, k: &mut u64, y: &mut S) with Fill { Fill::fill(x, k, y); }

pub fn main() -> u8 {
    let mut a = S { n: 0u64 };
    let mut b = 0u64;
    let mut c = S { n: 0u64 };
    handle { run(&mut a, &mut b, &mut c) } with {
        Fill::fill(out, slot, other) => { out.n = 5u64; *slot = 5u64; other.set(); resume }
    };
    if a.n == 5u64 && b == 5u64 && c.n == 5u64 { 0u8 } else { 1u8 }
}
