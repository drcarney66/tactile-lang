//! x86_64 execution test: arrays across jumps. Swaps and rotations around loops, one value passed
//! to two block arguments, `break` with a value, early exits, and arrays inside structs and enums,
//! both small (moved in registers) and large (moved in memory).
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize};
use lang::copy::Copy;

fn swap_small(k: u64) -> u8 {
    let mut a: [u64; 4usize] = [1u64; 4usize];
    let mut b: [u64; 4usize] = [2u64; 4usize];
    let mut x = 1u64;
    let mut y = 2u64;
    for i in 0u64..k {
        let t = a;
        a = b;
        b = t;
        let u = x;
        x = y;
        y = u;
        a[0usize] += i;
        x += i;
        if a[0usize] != x || b[0usize] != y { return 1u8; }
    }
    if a[3usize] == b[3usize] || a[3usize] + b[3usize] != 3u64 { return 2u8; }
    0u8
}

fn rotate_large(k: u64) -> u8 {
    let mut a: [u64; 24usize] = [1u64; 24usize];
    let mut b: [u64; 24usize] = [2u64; 24usize];
    let mut c: [u64; 24usize] = [3u64; 24usize];
    let mut x = 1u64;
    let mut y = 2u64;
    let mut z = 3u64;
    for i in 0u64..k {
        let t = a;
        a = b;
        b = c;
        c = t;
        let u = x;
        x = y;
        y = z;
        z = u;
        c[23usize] += 10u64 * i;
        z += 10u64 * i;
        if a[23usize] != x || b[23usize] != y || c[23usize] != z { return 1u8; }
        let s = a;
        a = b;
        b = s;
        let v = x;
        x = y;
        y = v;
    }
    if a[0usize] + b[0usize] + c[0usize] != 6u64 { return 2u8; }
    if a[0usize] == b[0usize] || b[0usize] == c[0usize] { return 3u8; }
    if a[23usize] != x || b[23usize] != y || c[23usize] != z { return 4u8; }
    0u8
}

/// One value goes to two loop variables; a later write to one is not seen in the other.
fn twins(k: u64) -> u8 {
    let mut x: [u64; 12usize] = [1u64; 12usize];
    let mut y: [u64; 12usize] = [2u64; 12usize];
    let mut p: [u16; 6usize] = [1u16; 6usize];
    let mut q: [u16; 6usize] = [2u16; 6usize];
    for i in 0u64..k {
        let was = y[0usize];
        x[0usize] += 100u64;
        if y[0usize] != was { return 1u8; }
        let z = x;
        y = z;
        x = z;
        let pwas = q[5usize];
        p[5usize] += 100u16;
        if q[5usize] != pwas { return 2u8; }
        let r = p;
        q = r;
        p = r;
    }
    if x[0usize] != 1u64 + 100u64 * k || y[0usize] != x[0usize] { return 3u8; }
    if p[5usize] != 501u16 || q[5usize] != 501u16 { return 4u8; }
    0u8
}

/// `break` carries an array out of a loop that goes on writing another one.
fn broken(k: u64) -> u8 with div {
    let a: [u64; 10usize] = [3u64; 10usize];
    let mut b = a;
    let mut n = 0u64;
    let c: [u64; 10usize] = loop {
        b[(n % 10u64) as usize] += 10u64;
        n += 1u64;
        if n == k { break b; }
        if n == 10u64 { break a; }
    };
    if a[0usize] != 3u64 || a[9usize] != 3u64 { return 1u8; }
    if k <= 10u64 {
        if c[0usize] != 13u64 || c[9usize] != if k == 10u64 { 13u64 } else { 3u64 } { return 2u8; }
    } else {
        if c[0usize] != 3u64 || b[0usize] != 13u64 { return 3u8; }
    }
    0u8
}

fn early(k: u64) -> [u64; 12usize] {
    let mut a: [u64; 12usize] = [0u64; 12usize];
    let mut b: [u64; 12usize] = [7u64; 12usize];
    for i in 0u64..10u64 {
        let mut c = a;
        c[0usize] += 1u64;
        c[11usize] = i;
        if i == k { return b; }
        if i % 2u64 == 0u64 { b = c; continue; }
        a = c;
        if i == 7u64 { break; }
    }
    a
}

pub struct S { pub a: [u32; 5usize], pub k: u64, pub b: [u32; 5usize] }
pub enum E { A(S), N(u64) }
impl Copy for S {}
impl Copy for E {}

fn in_struct(n: u32) -> u8 {
    let s = S { a: [n; 5usize], k: 7u64, b: [n + 1u32; 5usize] };
    let mut t = s;
    t.a[2usize] = 50u32;
    if s.a[2usize] != n || t.a[2usize] != 50u32 { return 1u8; }
    let mut u = t;
    u.b = t.a;
    t.a = s.b;
    if u.b[2usize] != 50u32 || t.a[2usize] != n + 1u32 || u.a[2usize] != 50u32 { return 2u8; }
    let old = u;
    u.a = u.b;
    u.b = s.a;
    u.a[0usize] = 9u32;
    if old.a[0usize] != n || old.b[0usize] != n || u.a[0usize] != 9u32 || u.b[2usize] != n {
        return 3u8;
    }
    for i in 0usize..5usize {
        let w = t;
        t.a = t.b;
        t.b = w.a;
        t.a[i] += 1u32;
        if t.b[i] != w.a[i] || t.a[i] != w.b[i] + 1u32 { return 4u8; }
    }
    0u8
}

fn in_enum(k: u64) -> u8 {
    let s = S { a: [1u32; 5usize], k: k, b: [2u32; 5usize] };
    let mut e = E::A(s);
    let mut want = 1u32;
    for i in 0u64..8u64 {
        match e {
            E::A(p) => {
                let mut q = p;
                q.a[4usize] += 1u32;
                if p.a[4usize] != want || q.a[4usize] != want + 1u32 { return 1u8; }
                want += 1u32;
                e = if i == k { E::N(q.a[4usize] as u64) } else { E::A(q) };
            }
            E::N(v) => {
                if v != 2u64 + k { return 2u8; }
                e = E::A(s);
                want = 1u32;
            }
        }
    }
    if s.a[4usize] != 1u32 || s.k != k { return 3u8; }
    0u8
}

pub fn main() -> u8 with div {
    let v = swap_small(7u64);
    if v != 0u8 { return v; }
    let v = rotate_large(8u64);
    if v != 0u8 { return 10u8 + v; }
    let v = twins(5u64);
    if v != 0u8 { return 20u8 + v; }
    for k in 1u64..13u64 {
        let v = broken(k);
        if v != 0u8 { return 30u8 + v; }
    }
    // The first even round copies `a` into `b`; the odd rounds advance `a`.
    let e = early(5u64);
    if e[0usize] != 3u64 || e[11usize] != 4u64 { return 41u8; }
    let e = early(0u64);
    if e[0usize] != 7u64 || e[11usize] != 7u64 { return 42u8; }
    let e = early(100u64);
    if e[0usize] != 4u64 || e[11usize] != 7u64 { return 43u8; }
    let v = in_struct(3u32);
    if v != 0u8 { return 50u8 + v; }
    let v = in_enum(3u64);
    if v != 0u8 { return 60u8 + v; }
    0u8
}
