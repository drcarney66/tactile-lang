//! Nothing reads `ghost` on a `use`, so it is refused.
#![oracle(check_err("misplaced-modifier"))]

use lang::int::{u64, u8};

mod m {
    use lang::int::u64;
    pub fn f() -> u64 {
        7u64
    }
}

ghost use m::f;

pub fn main() -> (code: u8) {
    let x = f();
    u8::truncate(x)
}
