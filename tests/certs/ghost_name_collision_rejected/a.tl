use lang::int::u64;

pub ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

pub ghost fn g() -> u64 { 0u64 }
