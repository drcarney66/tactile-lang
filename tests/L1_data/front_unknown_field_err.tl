//! Front-end negative oracle: a `.name` or `.index` must name a field of the value's type. Each of
//! these read an unrelated part of the value before the check.
#![oracle(check_err("unknown-name"))]

use lang::int::u32;

pub struct Pair { pub a: u32, pub b: u32 }

enum Shape { One(u32), None }

pub fn by_position() -> (r: u32) {
    let p = Pair { a: 1u32, b: 2u32 };
    p.0
}

pub fn past_the_end() -> (r: u32)
    ensures true
{
    let t = (1u32, 2u32);
    assert(t.5 == t.5);
    t.0
}

pub fn of_an_enum() -> (r: u32) {
    let s = Shape::One(1u32);
    s.0
}
