//! `==`, `!=` and the derived orderings read whole values: nested structs, tuples and arrays that
//! differ only past their first word are unequal. The back end may refuse a unit, but what it
//! emits must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u32, u64};

struct Inner {
    a: u8,
    b: u64,
    c: u32,
}

struct Outer {
    x: u64,
    inner: Inner,
    pair: (u64, u64),
    arr: [u64; 3],
}

#[derive(Eq, Ord)]
struct Version {
    major: u64,
    minor: u64,
    patch: u32,
}

fn outer(b: u64, c: u32, second: u64, last: u64) -> Outer {
    Outer {
        x: 1u64,
        inner: Inner { a: 2u8, b: b, c: c },
        pair: (3u64, second),
        arr: [4u64, 5u64, last],
    }
}

fn check_eq(a: u64, b: u64) -> u8 {
    let base = outer(10u64, 11u32, 12u64, 13u64);
    let same = outer(10u64, 11u32, 12u64, 13u64);
    if base != same { return 1u8; }
    if !(base == same) { return 2u8; }
    let d1 = outer(a, 11u32, 12u64, 13u64);
    if base == d1 { return 3u8; }
    if !(base != d1) { return 4u8; }
    let d2 = outer(10u64, 7u32, 12u64, 13u64);
    if base == d2 { return 5u8; }
    let d3 = outer(10u64, 11u32, a, 13u64);
    if base == d3 { return 6u8; }
    let d4 = outer(10u64, 11u32, 12u64, b);
    if base == d4 { return 7u8; }
    let t1 = ((1u64, 2u64), (3u64, a));
    let t2 = ((1u64, 2u64), (3u64, b));
    if t1 == t2 { return 8u8; }
    if !(t1 != t2) { return 9u8; }
    0u8
}

fn version(major: u64, minor: u64, patch: u32) -> Version {
    Version { major: major, minor: minor, patch: patch }
}

fn check_ord(a: u64, b: u64) -> u8 {
    let x = version(1u64, a, 9u32);
    let y = version(1u64, b, 0u32);
    if !(x < y) { return 1u8; }
    if !(y > x) { return 2u8; }
    if x >= y { return 3u8; }
    if y <= x { return 4u8; }
    let z = version(1u64, a, 9u32);
    if !(x <= z) { return 5u8; }
    if !(x >= z) { return 6u8; }
    if x < z { return 7u8; }
    if x > z { return 8u8; }
    let t = (1u64, a);
    let u = (1u64, b);
    if !(t < u) { return 9u8; }
    if t > u { return 10u8; }
    0u8
}

pub fn main() -> u8 {
    let e = check_eq(21u64, 22u64);
    if e != 0u8 { return e; }
    let o = check_ord(5u64, 6u64);
    if o != 0u8 { return 20u8.wrapping_add(o); }
    0u8
}
