use lang::int::u64;

pub struct S { pub v: u64 }
use crate::m::S as Z;

impl Z {
    pub fn k(x: u64) -> (r: u64)
        requires x != 0u64
    {
        100u64 / x
    }
}
