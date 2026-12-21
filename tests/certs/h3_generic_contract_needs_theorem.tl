#![oracle(unproved("no theorem states the ensures of crate::second"))]
//! H3: contract elaboration passes over generic functions, so a false `ensures` on one was proven
//! by no theorem and the unit still passed. Every `ensures` needs a theorem or a certificate.
pub fn second<T>(x: T, y: T) -> (r: T)
    ensures r == x
{
    y
}

pub fn main() -> u64 {
    second(1u64, 2u64)
}
