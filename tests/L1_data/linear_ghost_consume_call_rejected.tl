//! A ghost function cannot take an executable linear value away in a `ghost` block.
#![oracle(check_err("ghost-consume"))]

use lang::int::{u8, u64};

linear struct Handle { fd: u64 }

ghost fn forget(h: Handle) {
    let Handle { fd } = h;
}

fn f(h: Handle) {
    ghost { forget(h); }
}

pub fn main() -> u8 { 0u8 }
