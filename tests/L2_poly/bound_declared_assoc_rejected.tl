//! What a trait declares of an associated type, each `impl` must meet.
#![oracle(check_err("trait-bound-unsatisfied"))]

pub trait Source {
    type Item: Copy;
}
pub struct K {}
pub struct One {}
impl Source for One {
    type Item = K;
}

pub fn main() -> u8 { 0u8 }
