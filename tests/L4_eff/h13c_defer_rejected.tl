//! H13c: deferred blocks run in reverse order at block exit, `return` and `continue`, after the
//! returned value is computed. The C back end reads it after the block (`early(true)` gives 6,
//! not 5), so a unit with a `defer` is refused.
#![oracle(rejected)]

use lang::int::u64;

fn order() -> (r: u64)
    ensures r == 123u64
{
    let mut x = 0u64;
    {
        defer { x = x.wrapping_mul(10u64).wrapping_add(3u64); }
        defer { x = x.wrapping_mul(10u64).wrapping_add(2u64); }
        x = 1u64;
    }
    x
}

fn early(stop: bool) -> (r: u64)
    ensures r >= 5u64
{
    let mut x = 5u64;
    {
        defer { x = 6u64; }
        if stop {
            return x;
        }
    }
    x
}

fn looped() -> (r: u64) {
    let mut n = 0u64;
    let mut i = 0u64;
    while i < 3u64
        decreases 3u64 - i
    {
        defer { n = n.wrapping_add(10u64); }
        i = i + 1u64;
        if i == 2u64 {
            continue;
        }
        n = n.wrapping_add(1u64);
    }
    n
}

pub fn main() -> (r: u64) {
    order()
        .wrapping_add(early(true).wrapping_mul(1000u64))
        .wrapping_add(early(false).wrapping_mul(10000u64))
        .wrapping_add(looped().wrapping_mul(100000u64))
        % 251u64
}
