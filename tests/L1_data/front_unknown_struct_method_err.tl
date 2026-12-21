//! Front-end negative oracle: a type declared in the unit has only the methods the unit and the
//! library traits give it.
#![oracle(check_err("unknown-name"))]

use lang::int::u64;

struct Counter { n: u64 }

pub fn main() -> (r: u64) {
    let c = Counter { n: 1u64 };
    c.nothing()
}
