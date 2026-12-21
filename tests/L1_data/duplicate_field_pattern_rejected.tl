//! A pattern naming a field twice bound its one linear value to two names.
#![oracle(check_err("duplicate-field"))]

use lang::int::{u8, u64};

linear struct L { v: u64 }
fn take(l: L) -> u64 { let L { v } = l; v }
linear struct W { a: L }

fn f() -> u64 with trap {
    let w = W { a: L { v: 21u64 } };
    let W { a: x, a: y } = w;
    take(x) + take(y)
}

pub fn main() -> u8 with trap { u8::truncate(f()) }
