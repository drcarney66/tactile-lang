//! A `match` in a `ghost` block cannot take apart an executable linear value.
#![oracle(check_err("ghost-consume"))]

use lang::int::{u8, u64};

linear struct Handle { fd: u64 }

fn f(h: Handle) {
    ghost { match h { Handle { fd } => {} } }
}

pub fn main() -> u8 { 0u8 }
