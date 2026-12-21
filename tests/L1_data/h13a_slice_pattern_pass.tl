//! Slice patterns `[]`, `[a, b]` and `[a, b, ..]` test the length and bind the elements.
#![oracle(pass)]
#![run(139)]

use lang::int::u64;

fn shape(s: &[u64]) -> (r: u64)
    ensures r <= 3u64
{
    match s {
        [] => 0u64,
        [_] => 1u64,
        [a, b] if *a < *b => 2u64,
        _ => 3u64,
    }
}

fn larger_head(s: &[u64]) -> (r: u64)
    requires s.len() >= 2usize
    ensures r == s[0usize] || r == s[1usize]
{
    match s {
        [a, b, ..] if *a > *b => *a,
        [_, b, ..] => *b,
        _ => s[0usize],
    }
}

pub fn main() -> (r: u64) {
    let one = [4u64];
    let two = [5u64, 9u64];
    let three = [7u64, 2u64, 1u64];
    shape(&one)
        .wrapping_mul(100u64)
        .wrapping_add(shape(&two).wrapping_mul(10u64))
        .wrapping_add(shape(&three))
        .wrapping_add(larger_head(&two))
        .wrapping_add(larger_head(&three))
}
