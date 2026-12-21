//! H12 (casts): `as` is checked even when the source type is only inferred from a later use. This
//! used to pass `r == 300` while the executable returns 44.
#![oracle(check_err("narrowing-cast"))]

use lang::int::{u8, u32, u64};

fn keep(v: u32) -> (r: u32)
    ensures r == v
{ v }

pub fn lossy() -> (r: u64)
    ensures r == 300u64
{
    let x = 300;
    let y = x as u8;
    let _kept = keep(x);
    y as u64
}

pub fn main() -> u8 { 0u8 }
