//! Ghost code gives a `ghost` field the type of the field.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u32, u8};

struct H { ghost t: u32 }
pub fn f() { let h = H { ghost t: true }; }

fn main() -> u8 { 0u8 }
