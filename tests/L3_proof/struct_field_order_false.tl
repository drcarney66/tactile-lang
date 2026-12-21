//! A struct literal is laid out in declaration order, whatever order it names the fields in.
#![oracle(refuted("f.ensures"))]

pub struct S { pub a: u64, pub b: u64 }

pub fn f(x: u64) -> (r: u64)
    ensures r == 7u64
{
    let s = S { b: 7u64, a: x };
    s.a
}
