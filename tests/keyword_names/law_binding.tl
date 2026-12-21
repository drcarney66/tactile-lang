//! `law` written as a binding is refused by name and line. Error recovery used to read it as a
//! `law` item and drop the rest of the block, and code generation went on without it.
#![oracle(parse_err)]

use lang::int::u64;

fn f() {
    let law = 1u64;
}

pub fn main() -> u64 {
    f();
    0u64
}
