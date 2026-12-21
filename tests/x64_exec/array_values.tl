//! x86_64 execution test: arrays are values although the back end updates them in place and shares
//! frame slots between them. Each check reads a value that a wrong update or share overwrites: old
//! versions after a write, one array passed twice, arrays live across calls, slices of arrays that
//! nothing else reads again, and narrow elements.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize};
use lang::copy::Copy;

fn make(seed: u64) -> [u64; 16usize] with div {
    let mut a: [u64; 16usize] = [0u64; 16usize];
    for i in 0usize..16usize { a[i] = seed + (i as u64); }
    a
}
/// 0 if `a` still holds `seed, seed + 1, ...`.
fn check(a: [u64; 16usize], seed: u64) -> u8 with div {
    for i in 0usize..16usize { if a[i] != seed + (i as u64) { return 1u8; } }
    0u8
}

/// Every version of an array stays readable after the next one is written.
fn versions(n: u8) -> u8 {
    let x: [u8; 3usize] = [n, n + 1u8, n + 2u8];
    let mut y = x;
    y[0usize] = 90u8;
    let mut z = y;
    z[1usize] = 91u8;
    let mut w = z;
    w[2usize] = 92u8;
    if x[0usize] != n || x[1usize] != n + 1u8 || x[2usize] != n + 2u8 { return 1u8; }
    if y[0usize] != 90u8 || y[1usize] != n + 1u8 || y[2usize] != n + 2u8 { return 2u8; }
    if z[0usize] != 90u8 || z[1usize] != 91u8 || z[2usize] != n + 2u8 { return 3u8; }
    if w[0usize] != 90u8 || w[1usize] != 91u8 || w[2usize] != 92u8 { return 4u8; }
    0u8
}

/// The previous value of a loop-carried array, read after the write of the next one.
fn history(n: u64) -> u8 with div {
    let mut cur: [u32; 8usize] = [1u32; 8usize];
    let mut long: [u64; 16usize] = make(n);
    for i in 0usize..40usize {
        let k = i % 8usize;
        let prev = cur;
        cur[k] += 1u32;
        if prev[k] + 1u32 != cur[k] { return 1u8; }
        if prev[(k + 1usize) % 8usize] != cur[(k + 1usize) % 8usize] { return 2u8; }
        let was = long;
        long[i % 16usize] += 1000u64;
        if was[i % 16usize] + 1000u64 != long[i % 16usize] { return 3u8; }
    }
    if cur[0usize] != 6u32 { return 4u8; }
    0u8
}

fn bump_copy(mut a: [u64; 16usize]) -> u64 with div {
    for i in 0usize..16usize { a[i] += 1000u64; }
    a[0usize]
}
/// `a` must not see the writes to `b`, even when both arguments are one array.
fn twice(a: [u64; 16usize], mut b: [u64; 16usize]) -> u8 with div {
    for i in 0usize..16usize { b[i] += 1000u64; }
    for i in 0usize..16usize { if a[i] + 1000u64 != b[i] { return 1u8; } }
    0u8
}
fn poke(a: &mut [u64; 16usize]) { a[0usize] = 7u64; }

fn across_calls(n: u64) -> u8 with div {
    let x = make(n);
    let y = make(n + 100u64);
    if bump_copy(x) != n + 1000u64 { return 1u8; }
    let mut z = make(n + 200u64);
    poke(&mut z);
    if twice(x, x) != 0u8 { return 2u8; }
    if twice(y, y) != 0u8 { return 3u8; }
    if check(x, n) != 0u8 { return 4u8; }
    if check(y, n + 100u64) != 0u8 { return 5u8; }
    if z[0usize] != 7u64 || z[15usize] != n + 215u64 { return 6u8; }
    let old = z;
    poke(&mut z);
    z[1usize] = 8u64;
    if old[1usize] != n + 201u64 { return 7u8; }
    0u8
}

fn sum(s: &[u64]) -> u64 with div {
    let mut t = 0u64;
    for i in 0usize..s.len() { t += s[i]; }
    t
}

/// A slice keeps its array's storage: arrays made after it must not land there.
fn views(n: u64, c: bool) -> u8 with div {
    let u = make(n);
    let s = u.as_slice();
    let v = make(n + 50u64);
    let w = make(n + 90u64);
    if sum(s) != 16u64 * n + 120u64 { return 1u8; }
    if check(v, n + 50u64) != 0u8 || check(w, n + 90u64) != 0u8 { return 2u8; }
    let p = make(n + 1u64);
    let q = make(n + 2u64);
    let t: &[u64] = if c { p.as_slice() } else { q.as_slice() };
    let r = make(n + 3u64);
    let o = make(n + 4u64);
    let o2 = make(n + 5u64);
    let o3 = make(n + 6u64);
    if t[0usize] != if c { n + 1u64 } else { n + 2u64 } { return 4u8; }
    if r[0usize] + o[0usize] + o2[0usize] + o3[0usize] != 4u64 * n + 18u64 { return 3u8; }
    let a = make(n + 5u64);
    let b = make(n + 6u64);
    let mut held: &[u64] = a.as_slice();
    for i in 0usize..8usize {
        let fresh = make(n + 300u64 + (i as u64));
        if fresh[i] != n + 300u64 + 2u64 * (i as u64) { return 5u8; }
        let want = if i > 3usize { n + 6u64 } else { n + 5u64 };
        if held[i] != want + (i as u64) { return 6u8; }
        if i == 3usize { held = b.as_slice(); }
    }
    0u8
}

pub struct Narrow { pub b: [u8; 5usize], pub h: [u16; 3usize], pub f: [bool; 9usize] }
impl Copy for Narrow {}

/// In-place writes of one, two and one bytes leave the neighbours alone.
fn narrow(n: u8) -> u8 {
    let mut a: [u8; 5usize] = [n; 5usize];
    let mut h: [u16; 3usize] = [500u16; 3usize];
    let mut f: [bool; 9usize] = [false; 9usize];
    let first = Narrow { b: a, h: h, f: f };
    for i in 0usize..5usize {
        a[i] = n + u8::truncate(i);
        h[i % 3usize] += 1u16;
        f[2usize * i % 9usize] = true;
    }
    for i in 0usize..5usize {
        if a[i] != n + u8::truncate(i) { return 1u8; }
        if first.b[i] != n { return 2u8; }
    }
    if h[0usize] != 502u16 || h[1usize] != 502u16 || h[2usize] != 501u16 { return 3u8; }
    if !f[0usize] || !f[2usize] || f[3usize] || !f[8usize] || f[7usize] { return 4u8; }
    if first.h[0usize] != 500u16 || first.f[0usize] { return 5u8; }
    0u8
}

pub struct P { pub x: u64, pub y: u64, pub z: u64 }
pub enum K { X(u64), Y(u64, u64) }
impl Copy for P {}
impl Copy for K {}

fn twice_p(a: P, mut b: P) -> u8 { b.x += 1u64; if a.x + 1u64 != b.x { 1u8 } else { 0u8 } }

/// Structs and enums without arrays are not copied by elaboration: only the back end keeps the
/// old value of `s` apart from the updated one.
fn plain(n: u64) -> u8 {
    let s = P { x: n, y: 2u64, z: 3u64 };
    let mut t = s;
    t.x = 100u64;
    if s.x != n || t.x != 100u64 { return 1u8; }
    let mut a = s;
    let mut b = t;
    for i in 0u64..5u64 {
        let w = a;
        a = b;
        b = w;
        a.y += i;
    }
    if a.x != 100u64 || a.y != 8u64 || b.x != n || b.y != 6u64 || a.z != 3u64 { return 2u8; }
    if twice_p(a, a) != 0u8 { return 3u8; }
    let mut k = K::Y(n, 2u64);
    let old = k;
    let mut hist = 0u64;
    for i in 0u64..6u64 {
        let prev = k;
        k = match k { K::X(v) => K::Y(v, i), K::Y(u, v) => K::X(u + v) };
        hist = hist * 100u64 + match prev { K::X(v) => v, K::Y(u, v) => u + 10u64 * v };
    }
    match old { K::Y(u, v) => { if u != n || v != 2u64 { return 4u8; } } K::X(_) => { return 5u8; } }
    if n == 5u64 && hist != 250717083811u64 { return 6u8; }
    0u8
}

pub fn main() -> u8 with div {
    let v = versions(3u8);
    if v != 0u8 { return v; }
    let v = history(5u64);
    if v != 0u8 { return 10u8 + v; }
    let v = across_calls(11u64);
    if v != 0u8 { return 20u8 + v; }
    let v = views(13u64, true);
    if v != 0u8 { return 30u8 + v; }
    let v = views(17u64, false);
    if v != 0u8 { return 40u8 + v; }
    let v = narrow(7u8);
    if v != 0u8 { return 50u8 + v; }
    let v = plain(5u64);
    if v != 0u8 { return 60u8 + v; }
    0u8
}
