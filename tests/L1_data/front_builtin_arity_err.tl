//! Front-end negative oracle: builtin integer methods take as many arguments as declared.
#![oracle(check_err("wrong-arity"))]

use lang::int::u64;

pub fn main() -> (r: u64) {
    let x = 5u64;
    x.wrapping_add(1u64, 2u64)
}
