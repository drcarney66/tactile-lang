//! A trait impl may not add `div` or `trap` to its trait method's row: `g` is taken to be total
//! through the trait, and would loop forever.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::int::{u64, u8};

pub trait Tr { fn f() -> u64; }
pub struct S;
impl Tr for S {
    fn f() -> u64 with div {
        while true {}
        0u64
    }
}

pub fn g<T: Tr>() -> u64 {
    let y: u64 = T::f();
    y
}

pub fn main() -> u8 {
    let r: u64 = g::<S>();
    u8::truncate(r)
}
