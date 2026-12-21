#![oracle(unproved("proof failed for law `S::get__f"))]
//! H3: two `S::get`s; the false contract of the second one gets its own theorem, not the first's.
use lang::int::{u8, u64};

pub mod a0 {
    use lang::int::u64;
    pub struct S;
    impl S {
        pub fn get(x: u64) -> (r: u64)
            ensures r == x
        { x }
    }
}

pub mod b {
    use lang::int::u64;
    pub struct S;
    impl S {
        pub fn get(x: u64) -> (r: u64)
            requires x == 987654321u64
            ensures r == 0u64
        { x }
    }
}

pub fn main() -> u8 { 0u8 }
