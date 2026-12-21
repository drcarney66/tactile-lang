#![oracle(unproved("proof failed for law `get__f"))]
//! H3: a false `ensures` on a trait impl method, true everywhere but on one input, needs a theorem.
use lang::int::{u8, u64};

pub trait Get {
    fn get(x: u64) -> (r: u64);
}
pub struct S;
impl Get for S {
    fn get(x: u64) -> (r: u64)
        requires x == 987654321u64
        ensures r == 0u64
    { x }
}

pub fn main() -> u8 { 0u8 }
