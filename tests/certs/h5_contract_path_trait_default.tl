#![oracle(unproved("unexpressible ensures in pick"))]
//! H5: `S::model` is a trait default method, not the free ghost fn `model`.
use lang::int::{u8, u64};

pub open(pub) ghost fn model(a: u64) -> u64 { a }

pub trait Pick {
    ghost fn model(a: u64) -> u64 { 0u64 }
}
pub struct S;
impl Pick for S {}

pub fn pick(a: u64) -> (r: u64)
    ensures r == S::model(a)
{
    a
}

pub fn main() -> u8 { 0u8 }
