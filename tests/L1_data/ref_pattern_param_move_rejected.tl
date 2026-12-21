//! A `&` pattern binds what is behind the reference without owning it: the caller keeps it.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::{u8, u64};

struct B { v: u64 }
fn sink(b: B) -> u64 { b.v }

fn g(&x: &B) -> u64 { sink(x) }

pub fn main() -> u8 with trap {
    let b = B { v: 21u64 };
    let n = g(&b);
    u8::truncate(n + sink(b))
}
