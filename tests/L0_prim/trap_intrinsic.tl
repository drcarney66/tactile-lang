//! `trap()` is an instruction in the emitted code. It was once an unresolved call to a symbol
//! named `trap`, so the object could not be linked.
#![oracle(pass)]
#![run(133)]

use lang::int::{u8, u64};
use lang::trap::{TrapKind, trap};

pub fn below_ten(x: u64) -> u64 with trap {
    if x >= 10u64 {
        trap(TrapKind::Abort(3u16));
    }
    x
}

pub fn main() -> u8 with trap {
    let a = below_ten(3u64);
    let b = below_ten(a.wrapping_add(20u64));
    u8::truncate(b)
}
