//! Front-end negative oracle: a type name that nothing declares or imports is rejected. It was
//! accepted before, and the C backend then returned 0 while the AArch64 code returned 5.
#![oracle(check_err("unknown-type"))]

use lang::int::u64;

pub fn main() -> (r: u64) {
    let x: Nope = 5u64;
    x
}
