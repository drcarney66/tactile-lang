//! `for &b in` a slice binds what the slice still holds.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::{u8, u64};

struct B { v: u64 }
fn sink(b: B) -> u64 { b.v }

fn g(bs: &[B]) -> u64 {
    let mut n = 0u64;
    for &b in bs.iter() {
        n = n.wrapping_add(sink(b));
    }
    n
}

pub fn main() -> u8 { 0u8 }
