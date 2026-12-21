//! x86_64 execution test: the register ABI and register block edges of shape v1, and what falls back
//! to memory: one to six parameter words with slices and `()` among them, narrow and signed values,
//! seven words, calls between the two ABIs, loop-carried swaps, blocks of more than nine words,
//! recursion, and frames over 1024 and 4096 bytes.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64};

// Each argument is one decimal digit of the result, so a permuted argument changes it.
fn p1(a: u64) -> u64 { a }
fn p2(a: u64, b: u64) -> u64 { a * 10u64 + b }
fn p3(a: u64, b: u64, c: u64) -> u64 { p2(p2(a, b), c) }
fn p4(a: u64, b: u64, c: u64, d: u64) -> u64 { p2(p3(a, b, c), d) }
fn p5(a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 { p2(p4(a, b, c, d), e) }
fn p6(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64 { p2(p5(a, b, c, d, e), f) }
fn p7(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64) -> u64 { p2(p6(a, b, c, d, e, f), g) }
// A register-ABI caller of a memory-ABI callee.
fn via_p7(x: u64) -> u64 { p7(x, x + 1u64, x + 2u64, x + 3u64, x + 4u64, x + 5u64, x + 6u64) }
fn rev6(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64 { p6(f, e, d, c, b, a) }
// Six words: a scalar, a slice, a scalar, a slice.
fn slices(k: u64, s: &[u32], m: u64, t: &[u8]) -> u64 {
    p6(k, s.len() as u64, s[1usize] as u64, m, t.len() as u64, t[0usize] as u64)
}
// Seven words: three slices and a scalar.
fn three(a: &[u64], b: &[u64], c: &[u64], k: usize) -> u64 { p3(a[k], b[k], c[k]) }
fn units(u: (), a: u64, v: (), b: u64) -> u64 { let _ = (u, v); p2(a, b) }
fn nothing() {}
fn ignore(a: u64, b: u64) { let _ = p2(a, b); }
fn choose(c: bool, a: u64, d: bool, b: u64) -> u64 { if c && !d { a } else { b } }
fn gt(a: u64, b: u64) -> bool { a > b }
fn narrow(a: u8, b: i8, c: u16, d: i16, e: u32, f: i32) -> i64 {
    (a as i64) + (b as i64) * 1000i64 + (c as i64) * 10000i64 + (d as i64) * 100000i64
        + (e as i64) * 1000000i64 + (f as i64) * 10000000i64
}
fn neg8(a: i8) -> i8 { 0i8 - a }
fn neg32(a: i32) -> i32 { 0i32 - a }
fn wrap8(a: u8, b: u8) -> u8 { a.wrapping_add(b) }
fn same(s: &[u64]) -> &[u64] { s }
fn len_of(s: &[u64]) -> usize { s.len() }
// The two slices trade places on every iteration.
fn alternate(x: &[u64], y: &[u64], n: usize) -> u64 {
    let mut s = x;
    let mut t = y;
    let mut acc = 0u64;
    for _ in 0usize..n { acc = acc * 10u64 + s[0usize]; let tmp = s; s = t; t = tmp; }
    acc
}
fn rotate3(n: u64) -> u64 {
    let mut a = 1u64;
    let mut b = 2u64;
    let mut c = 3u64;
    for _ in 0u64..n { let t = a; a = b; b = c; c = t; }
    p3(a, b, c)
}
// More than nine words are live around the loop.
fn rotate10(n: u64) -> u64 {
    let mut a = 0u64;
    let mut b = 1u64;
    let mut c = 2u64;
    let mut d = 3u64;
    let mut e = 4u64;
    let mut f = 5u64;
    let mut g = 6u64;
    let mut h = 7u64;
    let mut i = 8u64;
    let mut j = 9u64;
    for _ in 0u64..n {
        let t = a; a = b; b = c; c = d; d = e; e = f; f = g; g = h; h = i; i = j; j = t;
    }
    p2(p2(p2(p2(p2(p2(p2(p2(p2(a, b), c), d), e), f), g), h), i), j)
}
fn swap_arrays(n: u64) -> u64 {
    let mut a = [1u64, 2u64];
    let mut b = [3u64, 4u64];
    for _ in 0u64..n { let t = a; a = b; b = t; }
    p4(a[0usize], a[1usize], b[0usize], b[1usize])
}
fn fill12(n: usize) -> u64 {
    let mut a = [0u64; 12usize];
    for i in 0usize..n { a[i] = (i as u64) + 1u64; }
    let mut t = 0u64;
    for i in 0usize..12usize { t += a[i]; }
    t
}
// An edge turns an array into a slice.
fn pick_slice(c: bool) -> u64 {
    let a = [5u64, 6u64];
    let b = [7u64, 8u64, 9u64];
    let s: &[u64] = if c { &a } else { &b };
    (s.len() as u64) * 10u64 + s[1usize]
}
fn rsum(s: &[u64], i: usize) -> u64 with div {
    if i == s.len() { 0u64 } else { s[i] + rsum(s, i + 1usize) }
}
fn gcd(a: u64, b: u64) -> u64 with div { if b == 0u64 { a } else { gcd(b, a % b) } }
fn big_frame(k: u64) -> u64 { let a = [k; 200usize]; p2(a[199usize], a[0usize]) }
fn huge_frame(k: u64) -> u64 {
    let mut a = [0u64; 600usize];
    for i in 0usize..600usize { a[i] = (i as u64) + k; }
    p2(a[599usize], k)
}

pub fn main() -> u8 with div {
    if p1(7u64) != 7u64 { return 1u8; }
    if p2(1u64, 2u64) != 12u64 { return 2u8; }
    if p6(1u64, 2u64, 3u64, 4u64, 5u64, 6u64) != 123456u64 { return 3u8; }
    if p7(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64) != 1234567u64 { return 4u8; }
    if via_p7(1u64) != 1234567u64 { return 5u8; }
    if rev6(1u64, 2u64, 3u64, 4u64, 5u64, 6u64) != 654321u64 { return 6u8; }
    let w: [u32; 3usize] = [7u32, 8u32, 9u32];
    let y: [u8; 4usize] = [5u8, 0u8, 0u8, 0u8];
    if slices(1u64, &w, 2u64, &y) != 138245u64 { return 7u8; }
    let a: [u64; 2usize] = [1u64, 2u64];
    let b: [u64; 2usize] = [3u64, 4u64];
    let c: [u64; 2usize] = [5u64, 6u64];
    if three(&a, &b, &c, 1usize) != 246u64 { return 8u8; }
    if units((), 3u64, (), 4u64) != 34u64 { return 9u8; }
    nothing();
    ignore(1u64, 2u64);
    if choose(true, 1u64, false, 2u64) != 1u64 { return 10u8; }
    if choose(true, 1u64, true, 2u64) != 2u64 { return 11u8; }
    if !gt(3u64, 2u64) { return 12u8; }
    if gt(2u64, 3u64) { return 13u8; }
    if narrow(200u8, -3i8, 60000u16, -2i16, 4000000000u32, -5i32) != 4000000549797200i64 {
        return 14u8;
    }
    if neg8(-5i8) != 5i8 { return 15u8; }
    if neg8(neg8(-100i8)) != -100i8 { return 16u8; }
    if neg32(-7i32) != 7i32 { return 17u8; }
    if wrap8(200u8, 100u8) != 44u8 { return 18u8; }
    if len_of(same(&a)) != 2usize { return 19u8; }
    let x: [u64; 1usize] = [1u64];
    let z: [u64; 1usize] = [2u64];
    if alternate(&x, &z, 4usize) != 1212u64 { return 20u8; }
    if rotate3(4u64) != 231u64 { return 21u8; }
    if rotate10(3u64) != 3456789012u64 { return 22u8; }
    if swap_arrays(3u64) != 3412u64 { return 23u8; }
    if fill12(12usize) != 78u64 { return 24u8; }
    if pick_slice(true) != 26u64 { return 25u8; }
    if pick_slice(false) != 38u64 { return 26u8; }
    let v: [u64; 4usize] = [1u64, 2u64, 3u64, 4u64];
    if rsum(&v, 0usize) != 10u64 { return 27u8; }
    if gcd(1071u64, 462u64) != 21u64 { return 28u8; }
    if big_frame(3u64) != 33u64 { return 29u8; }
    if huge_frame(1u64) != 6001u64 { return 30u8; }
    0u8
}
