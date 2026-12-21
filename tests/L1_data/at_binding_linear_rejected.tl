//! `x @ y` binds the whole linear value twice: `l` would be taken apart twice.
#![oracle(check_err("binding-alias"))]

use lang::int::u8;
use lang::int::u64;

linear struct L { v: u64 }
fn take(l: L) -> (r: u64) ensures r == l.v { let L { v } = l; v }

fn f() -> (r: u64) with trap ensures r == 42u64 {
    let l = L { v: 21u64 };
    match l { x @ y => take(x) + take(y) }
}

pub fn main() -> u8 with trap { u8::truncate(f()) }
