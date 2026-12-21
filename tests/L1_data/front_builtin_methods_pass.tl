//! `#[prim]` integer methods are operations, not calls: the program must run like its C build.
#![oracle(pass)]
#![run(161)]

use lang::int::u32;
use lang::int::u64;
use lang::int::u8;

fn mix(a: u64, b: u32) -> (r: u64) {
    let shl = a.wrapping_shl(b);
    let shr = a.wrapping_shr(b);
    let neg = a.wrapping_neg();
    let q = a.wrapping_div(7u64);
    let m = a.wrapping_rem(7u64);
    shl.wrapping_add(shr).wrapping_add(neg).wrapping_add(q).wrapping_add(m)
}

fn narrow(x: u8, s: u32) -> (r: u64) {
    let y = x.wrapping_shl(s);
    let z = x.wrapping_neg();
    (y as u64).wrapping_add((z as u64))
}

pub fn main() -> (r: u64) {
    let a = 100u64;
    let same = a.copy();
    let t = if same.eq(&a) { 1u64 } else { 2u64 };
    mix(a, 67u32).wrapping_add(narrow(200u8, 9u32)).wrapping_add(t)
}
