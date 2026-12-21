//! x86_64 execution test: arrays (literal, splat, index, update, narrow elements, nested, large,
//! `&mut`), slices and iteration. (Sub-slicing is not tested: Core0 elaboration miscompiles it.)
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i32, i64};

pub struct Grid { pub cells: [[u64; 3usize]; 2usize], pub tag: u8 }

fn sum(s: &[u64]) -> u64 with div {
    let mut t = 0u64;
    let mut i = 0usize;
    while i < s.len() decreases s.len() - i { t += s[i]; i += 1usize; }
    t
}
fn sum8(s: &[u8]) -> u64 with div {
    let mut t = 0u64;
    for i in 0usize..s.len() { t += s[i] as u64; }
    t
}
fn fill(a: &mut [u32; 5usize]) {
    for i in 0usize..5usize { a[i] = u32::truncate(i) * 3u32; }
}
fn bump_all(s: &mut [u64]) {
    for i in 0usize..s.len() { s[i] += 100u64; }
}
fn large() -> u64 with div {
    let mut a: [u64; 1024usize] = [0u64; 1024usize];
    for i in 0usize..1024usize { a[i] = i as u64; }
    sum(a.as_slice())
}
fn sorted_sum(mut a: [u16; 6usize]) -> u64 {
    for i in 0usize..6usize {
        for j in 0usize..5usize {
            if a[j] > a[j + 1usize] { let t = a[j]; a[j] = a[j + 1usize]; a[j + 1usize] = t; }
        }
    }
    let mut t = 0u64;
    for i in 0usize..6usize { t = t * 10u64 + (a[i] as u64); }
    t
}
fn neg_elems() -> i64 {
    let a: [i8; 4usize] = [-1i8, -2i8, -3i8, -4i8];
    let mut t = 0i64;
    for i in 0usize..4usize { if a[i] < 0i8 { t = t - 1i64; } }
    t
}

pub fn main() -> u8 with div {
    let a: [u64; 5usize] = [1u64, 2u64, 3u64, 4u64, 5u64];
    if a[0usize] + a[4usize] != 6u64 { return 1u8; }
    if sum(a.as_slice()) != 15u64 { return 2u8; }
    let z: [u8; 9usize] = [7u8; 9usize];
    if sum8(z.as_slice()) != 63u64 { return 3u8; }
    let mut f: [u32; 5usize] = [0u32; 5usize];
    fill(&mut f);
    if f[4usize] != 12u32 { return 4u8; }
    if f[1usize] != 3u32 { return 5u8; }
    let mut b: [u64; 3usize] = [1u64, 2u64, 3u64];
    b[1usize] = 20u64;
    if b[0usize] + b[1usize] + b[2usize] != 24u64 { return 6u8; }
    if large() != 523776u64 { return 7u8; }
    let s: [u16; 6usize] = [5u16, 3u16, 1u16, 6u16, 2u16, 4u16];
    if sorted_sum(s) != 123456u64 { return 8u8; }
    if s[0usize] != 5u16 { return 9u8; }
    if neg_elems() != -4i64 { return 10u8; }
    let mut g = Grid { cells: [[1u64, 2u64, 3u64], [4u64, 5u64, 6u64]], tag: 3u8 };
    g.cells[1usize][2usize] = 60u64;
    let row = g.cells[1usize];
    if row[0usize] + row[2usize] != 64u64 { return 11u8; }
    if g.cells[0usize][1usize] != 2u64 { return 12u8; }
    if g.tag != 3u8 { return 13u8; }
    let w: [u64; 6usize] = [10u64, 11u64, 12u64, 13u64, 14u64, 15u64];
    let ws = w.as_slice();
    if ws.len() != 6usize { return 14u8; }
    if sum(ws) != 75u64 { return 15u8; }
    let mut t = 0u64;
    for i in 0usize..ws.len() { t = t * 3u64 + ws[i]; }
    if t != 3819u64 { return 16u8; }
    0u8
}
