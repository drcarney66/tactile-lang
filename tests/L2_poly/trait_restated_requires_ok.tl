//! The `impl` restates the trait's `requires` with names that mean the same here.
#![oracle(pass)]

use lang::int::{u8, u64};

pub mod a {
    use lang::int::u64;
    pub const ZZ_LIM: u64 = 10u64;
    pub trait ZzSmall {
        const CAP: u64;
        fn zz_take(&self, x: u64) -> (r: u64)
            requires x < ZZ_LIM
            requires x < Self::CAP;
    }
}

pub mod b {
    use lang::int::u64;
    use super::a::{ZzSmall, ZZ_LIM};
    pub struct S { pub a: u64 }
    impl ZzSmall for S {
        const CAP: u64 = 100u64;
        fn zz_take(&self, x: u64) -> (r: u64)
            requires x < ZZ_LIM
            requires x < Self::CAP
        { x }
    }
}

pub fn main() -> u8 {
    0u8
}
