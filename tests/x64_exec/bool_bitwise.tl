//! x86_64 execution test: `&`, `|` and `^` on `bool`, and their compound forms, give the truth
//! table and evaluate both sides. `main` returns the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u32};

struct S { on: bool }

fn and(a: bool, b: bool) -> bool { a & b }
fn or(a: bool, b: bool) -> bool { a | b }
fn xor(a: bool, b: bool) -> bool { a ^ b }
fn count(n: &mut u32, v: bool) -> bool { *n += 1u32; v }

/// `op` as a truth table: bit `2a + b` is the result for `(a, b)`.
fn table(op: u8) -> u8 {
    let mut t = 0u8;
    for i in 0u8..4u8 {
        let a = i >= 2u8;
        let b = (i & 1u8) == 1u8;
        let r = if op == 0u8 { and(a, b) } else if op == 1u8 { or(a, b) } else { xor(a, b) };
        let mut c = a;
        if op == 0u8 { c &= b; } else if op == 1u8 { c |= b; } else { c ^= b; }
        if r != c { t |= 16u8; }
        if r { t |= 1u8 << u32::narrow(i); }
    }
    t
}

pub fn main() -> u8 {
    if table(0u8) != 8u8 { return 1u8; }
    if table(1u8) != 14u8 { return 2u8; }
    if table(2u8) != 6u8 { return 3u8; }
    // Both sides run, whatever the left one is.
    let mut l = 0u32;
    let mut r = 0u32;
    if count(&mut l, false) & count(&mut r, true) { return 4u8; }
    if !(count(&mut l, true) | count(&mut r, false)) { return 5u8; }
    if count(&mut l, true) ^ count(&mut r, true) { return 6u8; }
    if l != 3u32 || r != 3u32 { return 7u8; }
    let mut t = true;
    t &= count(&mut l, false);
    t |= count(&mut l, true);
    t ^= count(&mut l, true);
    if t || l != 6u32 { return 8u8; }
    let x = 5u8;
    let c: bool = (x < 9u8) ^ (x > 1u8);
    if c || !((x == 5u8) & !(x == 6u8)) { return 9u8; }
    let mut s = S { on: true };
    let mut a = [false, true];
    s.on ^= true;
    a[0usize] |= true;
    a[1usize] &= s.on;
    if s.on || !a[0usize] || a[1usize] { return 10u8; }
    if (a[0usize] & true) != true || (false | a[1usize]) != false { return 11u8; }
    0u8
}
