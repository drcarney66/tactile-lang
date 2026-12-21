//! A local `use` does not let a `for` item over `&` be written.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use Color::Red;

pub enum Color { Red, Green }

pub struct S { pub n: u64 }

fn f(v: &[S; 1]) {
    for mut s in v.iter() {
        s.n = 5u64;
    }
}

pub fn main() -> u8 {
    let a = [S { n: 0u64 }];
    f(&a);
    assert(a[0usize].n == 0u64);
    if a[0usize].n == 0u64 { 0u8 } else { 1u8 }
}
