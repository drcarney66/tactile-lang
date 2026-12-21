//! Front-end negative oracle: a method the back ends implement by name exists only on the types
//! that have it (a struct has no `len`).
#![oracle(check_err("unknown-name"))]

use lang::int::u32;

pub struct S { pub v: u32 }

pub fn main() -> (r: u32) {
    let s = S { v: 1u32 };
    let n = s.len();
    1u32
}
