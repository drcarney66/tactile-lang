//! Calling a closure that took an executable linear value is taking it: ghost code cannot.
#![oracle(check_err("ghost-consume"))]

use lang::int::{u8, u64};

linear struct Handle { fd: u64 }
fn eat(h: Handle) { let Handle { fd: _ } = h; }

fn f(h: Handle) {
    let g = || eat(h);
    ghost { g(); }
}

pub fn main() -> u8 { 0u8 }
