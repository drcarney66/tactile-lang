//! x86_64 execution test: mutation through `&mut` arrays, slices, array elements and struct
//! fields, and value semantics of array and struct copies.
//! expect: 0
use lang::int::{u8, u32, u64, usize};

pub struct Acc { pub total: u64, pub hist: [u32; 4usize] }

fn add_one(x: &mut u64) { *x += 1u64; }
fn bump_all(s: &mut [u64]) {
    for i in 0usize..s.len() { s[i] += 100u64; }
}
fn reverse(a: &mut [u64; 6usize]) {
    for i in 0usize..3usize {
        let t = a[i];
        a[i] = a[5usize - i];
        a[5usize - i] = t;
    }
}
fn record(acc: &mut Acc, x: u64) {
    acc.total += x;
    let k = x % 4u64;
    if k == 0u64 { acc.hist[0usize] += 1u32; }
    else if k == 1u64 { acc.hist[1usize] += 1u32; }
    else if k == 2u64 { acc.hist[2usize] += 1u32; }
    else { acc.hist[3usize] += 1u32; }
}
fn take_copy(mut a: [u64; 3usize]) -> u64 { a[0usize] = 1000u64; a[0usize] }

pub fn main() -> u8 {
    let mut x = 10u64;
    add_one(&mut x);
    add_one(&mut x);
    if x != 12u64 { return 1u8; }
    let mut a: [u64; 6usize] = [1u64, 2u64, 3u64, 4u64, 5u64, 6u64];
    reverse(&mut a);
    if a[0usize] != 6u64 { return 2u8; }
    if a[5usize] != 1u64 { return 3u8; }
    add_one(&mut a[2usize]);
    if a[2usize] != 5u64 { return 4u8; }
    let mut acc = Acc { total: 0u64, hist: [0u32; 4usize] };
    for i in 0u64..11u64 { record(&mut acc, i); }
    if acc.total != 55u64 { return 5u8; }
    if acc.hist[0usize] != 3u32 { return 6u8; }
    if acc.hist[3usize] != 2u32 { return 7u8; }
    add_one(&mut acc.total);
    if acc.total != 56u64 { return 8u8; }
    let b: [u64; 3usize] = [7u64, 8u64, 9u64];
    if take_copy(b) != 1000u64 { return 9u8; }
    if b[0usize] != 7u64 { return 10u8; }
    let mut c = b;
    c[1usize] = 80u64;
    if b[1usize] != 8u64 { return 11u8; }
    if c[1usize] != 80u64 { return 12u8; }
    let p = acc;
    if p.total != 56u64 { return 13u8; }
    0u8
}
