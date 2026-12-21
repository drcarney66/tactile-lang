//! Operands are read left to right, so none of these may be written by a later one while a
//! `&mut` borrow of it is live: the back ends read some of them after the write.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u32, u64, usize};

pub struct S { pub x: u64 }

#[derive(Copy, Clone)]
pub struct C { pub x: u64 }
impl C {
    fn plus(self, k: u64) -> u64 { self.x * 10u64 + k }
}

pub struct G<T> { pub a: T, pub b: T }

pub enum E { V(u64, u64), W }

fn bump(n: &mut u64) -> u64 { *n += 10u64; 1u64 }
fn bump_s(s: &mut S) -> u64 { s.x += 10u64; 1u64 }
fn bump_c(c: &mut C) -> u64 { c.x += 10u64; 1u64 }
fn set_a(a: &mut [u64; 2usize]) -> u64 { a[0usize] = 9u64; 0u64 }
fn set32(n: &mut u32) -> u32 { *n = 100u32; 1u32 }
fn pair(a: u64, b: u64) -> u64 { a * 100u64 + b }
fn head(a: [u64; 2usize], k: u64) -> u64 { a[0usize] + k }

fn binary() -> u8 {
    let mut x = 5u8;
    let r = &mut x;
    if x + { *r = 250u8; 10u8 } != 15u8 { return 1u8; }
    let mut d = 0u8;
    let q = &mut d;
    if 100u8 / { d + { *q = 1u8; 1u8 } } != 100u8 { return 2u8; }
    0u8
}

fn places() -> u8 {
    let mut n = 1u64;
    let r = &mut n;
    if n + bump(r) != 2u64 { return 4u8; }
    let mut s = S { x: 1u64 };
    let q = &mut s;
    if s.x + bump_s(q) != 2u64 { return 8u8; }
    let mut a = [1u64, 2u64];
    let w = &mut a;
    if a[0usize] + set_a(w) != 1u64 { return 16u8; }
    0u8
}

fn through_param(p: &mut u64) -> u64 {
    let q = &mut *p;
    *p + bump(q)
}

fn arguments() -> u8 {
    let mut n = 1u64;
    let r = &mut n;
    if pair(n, bump(r)) != 101u64 { return 1u8; }
    let mut m = 1u64;
    let q = &mut m;
    if u64::wrapping_add(m, bump(q)) != 2u64 { return 2u8; }
    let mut a = [1u64, 2u64];
    let w = &mut a;
    if head(a, set_a(w)) != 1u64 { return 4u8; }
    let mut k = 1u64;
    if through_param(&mut k) != 2u64 { return 8u8; }
    0u8
}

fn receivers() -> u8 {
    let mut y = 3u64;
    let q = &mut y;
    if y.wrapping_add({ *q = 100u64; 0u64 }) != 3u64 { return 16u8; }
    let mut c = C { x: 1u64 };
    let r = &mut c;
    if c.plus(bump_c(r)) != 11u64 { return 32u8; }
    0u8
}

fn elements() -> u8 {
    let mut n = 1u64;
    let r = &mut n;
    let t = (n, bump(r));
    if t.0 != 1u64 { return 1u8; }
    let mut m = 1u64;
    let q = &mut m;
    let a = [m, bump(q)];
    if a[0usize] != 1u64 { return 2u8; }
    let mut k = 1u64;
    let w = &mut k;
    let e = E::V(k, bump(w));
    let v = match e { E::V(first, _) => first, E::W => 100u64 };
    if v != 1u64 { return 4u8; }
    let mut g = 1u64;
    let z = &mut g;
    let p = G { a: g, b: bump(z) };
    if p.a != 1u64 { return 8u8; }
    0u8
}

fn operators_and_bounds() -> u8 {
    let mut x = 5u32;
    let r = &mut x;
    if x << set32(r) != 10u32 { return 16u8; }
    let mut y = 0u64;
    let q = &mut y;
    if !(y < bump(q)) { return 32u8; }
    let mut lo = 1u64;
    let w = &mut lo;
    let mut sum = 0u64;
    for i in lo..(bump(w) + 3u64) { sum += i; }
    if sum != 6u64 { return 64u8; }
    0u8
}

pub fn main() -> u8 with div {
    binary() + places() + arguments() + receivers() + elements() + operators_and_bounds()
}
