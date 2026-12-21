use lang::int::u64;

/// Named like `std`'s clock, which has no `requires`.
pub fn monotonic_ns(x: u64) -> (r: u64)
    requires x != 0u64
{
    100u64 / x
}
