//! A ghost field took a value of any type.
#![oracle(check_err("type-mismatch"))]

use lang::ghost_num::Nat;
use lang::int::u8;

struct W { ghost n: Nat, v: u8 }

fn f() -> (r: W) {
    W { ghost n: true, v: 0u8 }
}

pub fn main() -> u8 { 0u8 }
