//! x86_64 execution test: `while`, `for` over ranges, `loop` with `break` values, `continue`,
//! nested loops, labels on the innermost loop, early returns, shadowing, and `if`/`match` as
//! expressions.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i32, i64};

fn count_primes(n: u64) -> u64 with div {
    let mut k = 0u64;
    let mut i = 2u64;
    while i < n decreases n - i {
        let mut d = 2u64;
        let mut p = true;
        while d * d <= i decreases i - d {
            if i % d == 0u64 { p = false; break; }
            d += 1u64;
        }
        if p { k += 1u64; }
        i += 1u64;
    }
    k
}
fn first_square_over(n: u64) -> u64 with div {
    let mut i = 0u64;
    loop {
        i += 1u64;
        if i * i <= n { continue; }
        break i * i;
    }
}
/// A label on the innermost loop is allowed: that is the only target Core0 keeps.
fn labelled() -> u64 with div {
    let mut hits = 0u64;
    'outer: for a in 1u64..20u64 {
        'inner: for b in 1u64..20u64 {
            if a * b > 40u64 { break 'inner; }
            if b % 7u64 == 0u64 { continue 'inner; }
            hits += 1u64;
        }
        if a == 15u64 { break 'outer; }
    }
    hits
}
fn find(s: &[u64], x: u64) -> usize {
    for i in 0usize..s.len() {
        if s[i] == x { return i; }
    }
    s.len()
}
fn collatz(mut n: u64) -> u64 with div {
    let mut steps = 0u64;
    while n != 1u64 {
        n = if n % 2u64 == 0u64 { n / 2u64 } else { 3u64 * n + 1u64 };
        steps += 1u64;
    }
    steps
}
fn gcd(a: u64, b: u64) -> u64 with div {
    let mut a = a;
    let mut b = b;
    while b != 0u64 { let t = a % b; a = b; b = t; }
    a
}
fn signed_sum(n: i64) -> i64 with div {
    let mut t = 0i64;
    let mut i = -n;
    while i <= n { t += i * i - 1i64; i += 1i64; }
    t
}

pub fn main() -> u8 with div {
    if count_primes(1000u64) != 168u64 { return 1u8; }
    if first_square_over(1000u64) != 1024u64 { return 2u8; }
    if labelled() != 99u64 { return 3u8; }
    let v: [u64; 4usize] = [9u64, 8u64, 7u64, 6u64];
    if find(v.as_slice(), 7u64) != 2usize { return 4u8; }
    if find(v.as_slice(), 5u64) != 4usize { return 5u8; }
    if collatz(27u64) != 111u64 { return 6u8; }
    if gcd(1071u64, 462u64) != 21u64 { return 7u8; }
    if signed_sum(10i64) != 749i64 { return 8u8; }
    let x = 5u64;
    let x = x * x;
    { let x = x + 1u64; if x != 26u64 { return 9u8; } }
    if x != 25u64 { return 10u8; }
    let mut acc = 0u64;
    for i in 0u64..100u64 {
        if i % 3u64 == 0u64 { continue; }
        if i > 50u64 { break; }
        acc += i;
    }
    if acc != 867u64 { return 11u8; }
    let big: [u32; 256usize] = [3u32; 256usize];
    let mut s = 0u32;
    for i in 0usize..256usize { s += big[i]; }
    if s != 768u32 { return 12u8; }
    0u8
}
