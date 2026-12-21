//! A turbofish on a function named through a module fixes its type arguments, so `300u64` does not
//! fit `id::<u8>`.
#![oracle(check_err("type-mismatch"))]

pub mod m {
    pub fn id<T>(x: T) -> (r: T) ensures r == x { x }
}

pub fn g() -> u64 {
    let y = m::id::<u8>(300u64);
    y
}

fn main() -> u8 { 0u8 }
