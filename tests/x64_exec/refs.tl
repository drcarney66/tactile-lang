//! expect: 195
//! Writes through `&mut` that the elaboration models: a `let` alias of a variable or field path, and
//! arguments that are places, copied in and written back.
use lang::int::{u8, u64, usize};

pub struct S { pub x: u64, pub y: u64 }
pub struct W { pub s: S }
pub enum E { A(u64), B }

impl S {
    fn add(&mut self, v: u64) { self.x += v; }
    fn inc(&mut self) { self.x += 1u64; }
}

impl E {
    fn get(&mut self) -> u64 { match *self { E::A(v) => v, E::B => 0u64 } }
}

fn bump(x: &mut u64) { *x += 1u64; }
fn two(x: &mut u64, y: &mut u64) { *x += 1u64; *y += 2u64; }
fn step(x: &mut u64, n: &mut usize) { *x += 1u64; *n += 1usize; }
fn set_first(s: &mut [u64]) { s[0usize] = 9u64; }
fn reborrow(x: &mut u64) { bump(x); bump(&mut *x); let y = &mut *x; *y += 1u64; }
fn early(x: &mut u64, stop: bool) { *x = 1u64; if stop { return; } *x = 2u64; }

pub fn main() -> u8 with div {
    let mut n = 0u64;
    let r = &mut n;
    while *r < 5u64 { *r += 1u64; }
    if *r == 5u64 { bump(r); }                      // n = 6

    let mut s = S { x: 0u64, y: 0u64 };
    let f = &mut s.x;
    for _i in 0u64..4u64 { *f += 2u64; bump(f); }   // s.x = 12
    s.add(s.x);
    s.inc();                                        // s.x = 25
    let mut sy = s.y;
    two(&mut s.x, &mut sy);                         // s.x = 26, sy = 2
    s.y = sy;

    let mut a = [1u64, 2u64];
    let v = &mut a;
    set_first(v);
    v[1usize] += 1u64;                              // a = [9, 3]
    let mut k = 0usize;
    // The index is named first: a later argument may not write a local an earlier one reads.
    let k0 = k;
    step(&mut a[k0], &mut k);
    let k1 = k;
    step(&mut a[k1], &mut k);                       // a = [10, 4], k = 2

    let mut p = 0u64;
    reborrow(&mut p);                               // p = 3
    let mut q = 9u64;
    let mut t = 9u64;
    early(&mut q, true);                            // q = 1
    early(&mut t, false);                           // t = 2

    let mut e = E::A(7u64);
    let g = e.get();

    let mut pair = (10u64, 1u64);
    let h = &mut pair.0;
    *h += 1u64;
    bump(&mut pair.1);                              // pair = (11, 2)

    let mut w = W { s: S { x: 1u64, y: 2u64 } };
    let inner = &mut w.s;
    inner.x += 10u64;
    let iy = &mut inner.y;
    *iy += 20u64;                                   // w.s = (11, 22)

    let small = n + s.x + s.y + a[0usize] + a[1usize] + (k as u64) + p + q + t + g;   // 63
    u8::truncate(small + pair.0 * 10u64 + pair.1 + w.s.x * 10u64 / 11u64 + w.s.y - 12u64)
}
