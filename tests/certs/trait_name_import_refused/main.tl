//! `Tr` here is `dep::m::Tr`, whose law is false of `S`, not this crate's `t::Tr`.
#![oracle(unproved("proof failed for law `S::get_law`"))]

use lang::int::{u8, u64};
use dep::m::Tr;
mod t;

pub struct S;

impl Tr for S {
    open fn get(&self) -> u64 { 0u64 }
    law get_law(a) by crush([S::get]);
}

pub fn main() -> u8 { 0u8 }
