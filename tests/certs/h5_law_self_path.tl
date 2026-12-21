#![oracle(unproved("proof failed for law `S::size_is_one`"))]
//! H5: `Self::size` in an impl law means `S::size`, which returns 2, not the free `size`.
use lang::int::{u8, u64};

pub open(pub) ghost fn size() -> u64 { 1u64 }

pub struct S;
impl S {
    pub open(pub) ghost fn size() -> u64 { 2u64 }
    pub law size_is_one()
        ensures Self::size() == 1u64
        by crush([Self::size]);
}

pub fn main() -> u8 { 0u8 }
