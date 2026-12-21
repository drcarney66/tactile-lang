//! A shorthand struct literal field is checked against the field type.
#![oracle(check_err("type-mismatch"))]

pub struct S { pub a: u8 }

pub fn f() -> (r: u64)
    ensures r == 1000u64
{
    let a = 1000u64;
    let s = S { a };
    s.a as u64
}
