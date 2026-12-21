//! The `Drop` of a type with a linear `ghost` field consumes the value it drops.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }

struct H { ghost t: Tok }

impl Drop for H {
    fn drop(self) {}
}

pub fn f() { let h = H { ghost t: Tok { n: 1u32 } }; }

fn main() -> u8 { 0u8 }
