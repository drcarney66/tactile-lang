#![oracle(refuted("pick.ensures"))]
//! H5: `S::LOW` names the associated constant (1); the root `LOW` (7) must not stand in.
use lang::int::{u8, u64};

pub const LOW: u64 = 7u64;

pub struct S;
impl S {
    pub const LOW: u64 = 1u64;
}

pub fn pick() -> (r: u64)
    ensures r == S::LOW
{
    7u64
}

pub fn main() -> u8 { 0u8 }
