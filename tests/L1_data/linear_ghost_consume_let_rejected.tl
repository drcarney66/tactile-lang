//! Ghost code is erased, so it cannot consume a linear value of executable code: `forget` would
//! drop the handle at run time and verify.
#![oracle(check_err("ghost-consume"))]

use lang::int::{u8, u64};

linear struct Handle { fd: u64 }

fn forget(h: Handle) {
    let ghost Handle { fd } = h;
}

pub fn main() -> u8 { 0u8 }
