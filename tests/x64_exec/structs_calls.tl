//! x86_64 execution test: structs (by value, returned, nested, narrow fields, `&mut`), tuples,
//! many arguments, recursion and multiple `&mut` scalars.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i64};

pub struct Small { pub a: u8, pub b: u16, pub c: u32, pub d: u8 }
pub struct Big { pub w: u64, pub x: u64, pub y: u64, pub z: u64, pub s: Small }
pub struct Point { pub x: u64, pub y: u64 }

fn mk_small(n: u8) -> Small { Small { a: n, b: 300u16, c: 70000u32, d: 9u8 } }
fn mk_big(k: u64) -> Big { Big { w: k, x: k + 1u64, y: k + 2u64, z: k + 3u64, s: mk_small(5u8) } }
fn sum_big(b: Big) -> u64 {
    b.w + b.x + b.y + b.z + (b.s.a as u64) + (b.s.b as u64) + (b.s.c as u64) + (b.s.d as u64)
}
fn bump(p: &mut Point, dx: u64) { p.x = p.x + dx; p.y = p.y * 2u64; }
fn bump_twice(p: &mut Point) { bump(p, 1u64); bump(p, 10u64); }
fn set_field(b: &mut Big) { b.s.b = 1000u16; b.z = 99u64; }
fn many(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64, j: u64) -> u64 {
    a * 1u64 + b * 2u64 + c * 3u64 + d * 4u64 + e * 5u64 + f * 6u64 + g * 7u64 + h * 8u64
        + i * 9u64 + j * 10u64
}
fn mixed(a: u8, p: Point, b: u16, q: Point, c: u32) -> u64 {
    (a as u64) + p.x * 10u64 + p.y * 100u64 + (b as u64) + q.x + q.y + (c as u64)
}
fn fib(n: u64) -> u64 with div { if n < 2u64 { n } else { fib(n - 1u64) + fib(n - 2u64) } }
fn is_even(n: u64) -> bool with div { if n == 0u64 { true } else { is_odd(n - 1u64) } }
fn is_odd(n: u64) -> bool with div { if n == 0u64 { false } else { is_even(n - 1u64) } }
fn swap(a: &mut u64, b: &mut u64) { let t = *a; *a = *b; *b = t; }
fn divmod(a: u64, b: u64) -> (u64, u64) { (a / b, a % b) }
fn neg(a: i64) -> i64 { 0i64 - a }
fn inc(c: &mut u8) { *c += 1u8; }

pub fn main() -> u8 with div {
    let s = mk_small(200u8);
    if s.a != 200u8 { return 1u8; }
    if s.b != 300u16 { return 2u8; }
    if s.c != 70000u32 { return 3u8; }
    if s.d != 9u8 { return 4u8; }
    let b = mk_big(10u64);
    if sum_big(b) != 70360u64 { return 5u8; }
    let mut p = Point { x: 3u64, y: 4u64 };
    bump_twice(&mut p);
    if p.x != 14u64 { return 6u8; }
    if p.y != 16u64 { return 7u8; }
    let mut bb = mk_big(1u64);
    set_field(&mut bb);
    if bb.s.b != 1000u16 { return 8u8; }
    if bb.z != 99u64 { return 9u8; }
    if bb.s.c != 70000u32 { return 10u8; }
    if bb.w != 1u64 { return 11u8; }
    if many(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 9u64, 10u64) != 385u64 { return 12u8; }
    let m = mixed(1u8, Point { x: 2u64, y: 3u64 }, 4u16, Point { x: 5u64, y: 6u64 }, 7u32);
    if m != 343u64 { return 13u8; }
    if fib(15u64) != 610u64 { return 14u8; }
    if !is_even(100u64) { return 15u8; }
    if is_odd(100u64) { return 16u8; }
    let mut x = 5u64;
    let mut y = 7u64;
    swap(&mut x, &mut y);
    if x != 7u64 { return 17u8; }
    if y != 5u64 { return 18u8; }
    let (q, r) = divmod(100u64, 7u64);
    if q != 14u64 { return 19u8; }
    if r != 2u64 { return 20u8; }
    if neg(neg(-5i64)) != -5i64 { return 21u8; }
    let mut c = 250u8;
    inc(&mut c);
    inc(&mut c);
    if c != 252u8 { return 22u8; }
    0u8
}
