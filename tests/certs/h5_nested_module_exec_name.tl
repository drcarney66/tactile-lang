//! Gate 5 regression (H5): a bare name of an enclosing module's item still compiles to that item.
//! `K` is `3`, so `r == 0` is false; were `K` left unbound in executable code it would compile
//! as `0` and this false contract would hold.
#![oracle(refuted("f.ensures"))]

use lang::int::{u8, u64};

mod a {
    pub const K: lang::int::u64 = 3u64;

    pub mod b {
        use lang::int::u64;

        pub fn f() -> (r: u64)
            ensures r == 0u64
        {
            K
        }
    }
}

pub fn main() -> u8 { 0u8 }
