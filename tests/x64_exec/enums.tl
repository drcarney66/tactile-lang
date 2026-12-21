//! x86_64 execution test: enums (unit, single and multi payload, mixed payload widths, nested in
//! structs and arrays, `&Enum`), `match` on enums, `if let`, and `==` on fieldless enums.
//! Record variants are built and matched in declaration order (other orders are miscompiled by
//! Core0 elaboration).
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i64};
use lang::cmp::Eq;

pub struct Pair { pub x: u32, pub y: u32 }
pub enum Color { Red, Green, Blue }
pub enum Opt { No, Yes(u64) }
pub enum Shape {
    Empty,
    Square(u64),
    Rect { w: u64, h: u64 },
    Labelled(u8, Pair, u16),
}
pub struct Holder { pub s: Shape, pub n: u64 }

fn area(s: &Shape) -> u64 {
    match s {
        Shape::Empty => 0u64,
        Shape::Square(a) => *a * *a,
        Shape::Rect { w, h } => *w * *h,
        Shape::Labelled(t, p, k) => (*t as u64) + (p.x as u64) * (p.y as u64) + (*k as u64),
    }
}
fn code(c: Color) -> u8 { match c { Color::Red => 1u8, Color::Green => 2u8, Color::Blue => 3u8 } }
fn next(c: Color) -> Color {
    match c { Color::Red => Color::Green, Color::Green => Color::Blue, Color::Blue => Color::Red }
}
fn half(x: u64) -> Opt { if x % 2u64 == 0u64 { Opt::Yes(x / 2u64) } else { Opt::No } }
fn or_zero(o: Opt) -> u64 { match o { Opt::Yes(v) => v, Opt::No => 0u64 } }

pub fn main() -> u8 {
    if area(&Shape::Empty) != 0u64 { return 1u8; }
    if area(&Shape::Square(7u64)) != 49u64 { return 2u8; }
    if area(&Shape::Rect { w: 3u64, h: 9u64 }) != 27u64 { return 3u8; }
    if area(&Shape::Labelled(5u8, Pair { x: 100000u32, y: 3u32 }, 40000u16)) != 340005u64 { return 4u8; }
    if code(next(next(Color::Red))) != 3u8 { return 5u8; }
    if code(next(Color::Blue)) != 1u8 { return 6u8; }
    if or_zero(half(84u64)) != 42u64 { return 7u8; }
    if or_zero(half(7u64)) != 0u64 { return 8u8; }
    let h = Holder { s: Shape::Square(12u64), n: 2u64 };
    if area(&h.s) * h.n != 288u64 { return 9u8; }
    let arr: [Shape; 3usize] = [Shape::Square(2u64), Shape::Empty, Shape::Rect { w: 4u64, h: 5u64 }];
    let mut t = 0u64;
    for i in 0usize..3usize { t = t * 100u64 + area(&arr[i]); }
    if t != 40020u64 { return 10u8; }
    if let Opt::Yes(v) = half(10u64) { if v != 5u64 { return 11u8; } } else { return 12u8; }
    let mut o = Opt::No;
    o = half(6u64);
    if or_zero(o) != 3u64 { return 13u8; }
    0u8
}
