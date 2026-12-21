//! `with T::Drop` covers the drop of any `T` value, however its type was written.
#![oracle(pass)]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub struct W<T> { v: T }

pub fn drop_it<T>(x: T) with T::Drop {
    let y: T = x;
}

pub fn wrap<T>(x: T) with T::Drop {
    let w = W { v: x };
}

pub fn main() -> u8 {
    drop_it(S { n: 1u64 });
    wrap(S { n: 2u64 });
    0u8
}
