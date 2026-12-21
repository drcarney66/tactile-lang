//! Two modules' structs named `S`: each use takes the one the resolver chose, so the false claim
//! about `b::S` is refuted instead of being read against `a::S`'s field order.
#![oracle(refuted("mk.ensures"))]

use lang::int::{u64, u8};

mod a {
    use lang::int::u64;
    pub struct S {
        pub x: u64,
        pub y: u64,
    }
}

mod b {
    use lang::int::u64;
    pub struct S {
        pub y: u64,
        pub x: u64,
    }
    pub fn mk() -> (r: S)
        ensures r.x == 4u64
    {
        S { y: 4u64, x: 3u64 }
    }
}

pub fn main() -> (code: u8)
    ensures code == 4u8
{
    let q = b::mk();
    u8::truncate(q.x)
}
