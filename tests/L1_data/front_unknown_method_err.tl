//! Front-end negative oracle: a method that neither the unit, `lang` nor `std` declares is an
//! error, not a call of an unknown symbol.
#![oracle(check_err("unknown-name"))]

use lang::int::u64;

pub fn main() -> (r: u64) {
    1u64.no_such_method(1u64)
}
