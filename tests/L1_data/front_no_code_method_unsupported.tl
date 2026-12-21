//! Front-end negative oracle: a method that no `impl` of the unit declares for its type has no
//! code, even when a library declares a method of that name. A single file takes the type error of
//! the check over the libraries, as a workspace does.
#![oracle(check_err("type-mismatch"))]

use lang::int::u64;

pub struct P { x: u64 }

pub fn main() -> (r: u64) {
    let p = P { x: 1u64 };
    p.write(1u64);
    7u64
}
