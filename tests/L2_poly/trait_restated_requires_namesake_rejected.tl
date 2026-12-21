//! The `impl` writes the trait's `requires` in the same words, but `zz_lim` names another function
//! in its module, so it says something else.
#![oracle(check_err("trait-requires"))]

use lang::int::{u8, u64};

pub mod a {
    use lang::int::u64;
    pub fn zz_lim() -> (r: u64) ensures r == 10u64 { 10u64 }
    pub trait ZzSmall {
        fn zz_take(&self, x: u64) -> (r: u64)
            requires x < zz_lim();
    }
}

pub mod b {
    use lang::int::u64;
    use super::a::ZzSmall;
    pub fn zz_lim() -> (r: u64) ensures r == 1000u64 { 1000u64 }
    pub struct S { pub a: u64 }
    impl ZzSmall for S {
        fn zz_take(&self, x: u64) -> (r: u64)
            requires x < zz_lim()
        { x }
    }
    pub fn zz_call() -> u64 {
        let l = zz_lim();
        let s = S { a: 0u64 };
        s.zz_take(500u64)
    }
}

pub fn main() -> u8 {
    let _ = b::zz_call();
    0u8
}
