//! A call to a generic function. There is no monomorphization yet; the call once resolved to a
//! missing symbol, or passed only the first word of a struct, under `verdict=pass`. The back end
//! may refuse this unit, but an object it does emit must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

struct P {
    x: u64,
    y: u64,
}

fn id<T>(x: T) -> T {
    x
}

pub fn main() -> u8 {
    let q = id(P { x: 1u64, y: 2u64 });
    if q.x != 1u64 || q.y != 2u64 { return 1u8; }
    if id(41u64) != 41u64 { return 2u8; }
    0u8
}
