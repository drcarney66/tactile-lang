//! `==`/`!=` on structs, tuples and data-carrying enums compare whole values. The back end once
//! compared only the first word and answered `verdict=pass`; it may refuse this unit, but an
//! object it does emit must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

struct P {
    x: u64,
    y: u64,
}

enum K {
    A(u64),
    B,
}

fn same_point(a: u64, b: u64) -> bool {
    let p = P { x: 1u64, y: a };
    let q = P { x: 1u64, y: b };
    p == q
}

fn same_payload(a: u64, b: u64) -> bool {
    let p = K::A(a);
    let q = K::A(b);
    p == q
}

fn differ_second(a: u64, b: u64) -> bool {
    let p = (1u64, a);
    let q = (1u64, b);
    p != q
}

pub fn main() -> u8 {
    if same_point(2u64, 3u64) { return 1u8; }
    if same_payload(2u64, 3u64) { return 2u8; }
    if !differ_second(2u64, 3u64) { return 3u8; }
    0u8
}
