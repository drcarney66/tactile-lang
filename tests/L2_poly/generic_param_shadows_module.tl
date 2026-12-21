//! The generic parameter `T` shadows the module `T`: `T::zero` is the trait's. The C back end used
//! to call the module's.
#![oracle(pass)]
#![run(0)]

use lang::int::{u64, u8};

mod T {
    use lang::int::u64;

    pub fn zero() -> u64 {
        7u64
    }
}

trait Zero {
    fn zero() -> u64;
}

struct S {}

impl Zero for S {
    fn zero() -> u64 {
        0u64
    }
}

fn get<T: Zero>() -> u64 {
    T::zero()
}

pub fn main() -> (code: u8) {
    u8::truncate(get::<S>())
}
