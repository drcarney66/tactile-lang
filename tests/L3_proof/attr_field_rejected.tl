//! Nothing reads an attribute on a field, so one there is refused.
#![oracle(check_err("misplaced-attribute"))]

use lang::int::{u64, u8};
use tactics_api::attrs::simp;

struct S {
    #[simp]
    n: u64,
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    if s.n == 0u64 { 0u8 } else { 1u8 }
}
