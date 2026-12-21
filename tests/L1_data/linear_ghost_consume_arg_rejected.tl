//! A `ghost` argument is erased, so an executable linear value passed as one is never consumed.
#![oracle(check_err("ghost-consume"))]

use lang::int::{u8, u64};

linear struct Handle { fd: u64 }

fn sink(ghost h: Handle) {
    ghost { let Handle { fd } = h; }
}

fn f(h: Handle) {
    sink(ghost h);
}

pub fn main() -> u8 { 0u8 }
