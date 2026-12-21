//! expect: 0
// `place = value` evaluates the value first, then the place: its indices and bounds checks come
// after the value, and are not reached if the value diverges.
use lang::int::{u8, u64, usize};

fn value_before_index() -> u8 {
    let mut x = 100u8;
    let mut a: [u8; 1usize] = [0u8];
    // `x + 10u8` would overflow if the index ran first.
    let mut y = 5u8;
    a[{ y = 250u8; 0usize }] = y + 10u8;
    if a[0usize] != 15u8 { return 1u8; }
    a[{ x = 5u8; 0usize }] = x;
    if a[0usize] != 100u8 || x != 5u8 { return 2u8; }
    0u8
}

fn value_moves_index() -> u8 {
    let mut a: [u8; 4usize] = [255u8, 0u8, 7u8, 0u8];
    let mut i = 0usize;
    let r = &mut i;
    a[i] += { *r = 2usize; 1u8 };
    if a[2usize] != 8u8 || a[0usize] != 255u8 { return 4u8; }
    0u8
}

fn set_index(i: &mut usize) -> u64 { *i = 1usize; 5u64 }

fn call_moves_index() -> u8 {
    let mut i = 0usize;
    let mut a = [0u64, 0u64];
    let r = &mut i;
    a[i] = set_index(r);
    if a[0usize] != 0u64 || a[1usize] != 5u64 { return 8u8; }
    0u8
}

fn put(a: &mut [u64; 2usize], i: usize) -> u8 {
    a[i] = if i < 2usize { 1u64 } else { return 3u8 };
    0u8
}

fn put_compound(a: &mut [u64], i: usize) -> u8 {
    a[i] += if i < a.len() { 1u64 } else { return 3u8 };
    0u8
}

fn value_diverges() -> u8 with div {
    let mut a = [0u64, 0u64];
    if put(&mut a, 7usize) != 3u8 { return 16u8; }
    if put_compound(&mut a, 7usize) != 3u8 { return 32u8; }
    let mut i = 0usize;
    while i < 10usize {
        a[i] = if i < 2usize { 1u64 } else { break };
        i += 1usize;
    }
    if a[0usize] + a[1usize] != 2u64 { return 64u8; }
    0u8
}

pub fn main() -> u8 with div {
    value_before_index() + value_moves_index() + call_moves_index() + value_diverges()
}
