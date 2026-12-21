//! A literal naming a field twice dropped the first linear value given.
#![oracle(check_err("duplicate-field"))]

use lang::int::{u8, u64};

linear struct L { v: u64 }
fn take(l: L) -> u64 { let L { v } = l; v }
linear struct W { a: L }

fn f() -> u64 {
    let w = W { a: L { v: 1u64 }, a: L { v: 2u64 } };
    let W { a } = w;
    take(a)
}

pub fn main() -> u8 with trap { u8::truncate(f()) }
