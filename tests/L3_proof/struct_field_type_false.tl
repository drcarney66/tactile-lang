//! A struct literal field is checked against the field type: the machine stores 232 in `a`,
//! where a proof read 1000.
#![oracle(check_err("type-mismatch"))]

pub struct S { pub a: u8 }

pub fn f() -> (r: u64)
    ensures r == 1000u64
{
    let s = S { a: 1000u64 };
    s.a as u64
}
