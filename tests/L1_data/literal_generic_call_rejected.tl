//! The C back end infers a type parameter from its arguments, so an unsuffixed literal makes `T`
//! an `i32` there, whatever the proof took it to be: `go` ran to a truncated value.
#![oracle(rejected)]

use lang::int::{u8, u64};

fn second<T>(a: T, b: T) -> T { b }

fn go() -> u64 {
    second(1, 5000000000u64)
}

pub fn main() -> u8 { if go() == 5000000000u64 { 0u8 } else { 1u8 } }
