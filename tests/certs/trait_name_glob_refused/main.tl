//! `Tr` here is `dep::m::Tr`, which the glob brings in: proving the law of `t::Tr` says nothing of it.
#![oracle(unproved("cannot tell which trait `Tr` is implemented"))]

use lang::int::{u8, u64};
use dep::m::*;
mod t;

pub struct S;

impl Tr for S {
    open fn get(&self) -> u64 { 0u64 }
    law get_law(a) by crush([S::get]);
}

pub fn main() -> u8 { 0u8 }
