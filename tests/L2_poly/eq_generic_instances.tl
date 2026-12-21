//! `==` inside a generic instance compares whole values of the type it is instantiated at. The
//! back end may refuse a unit, but what it emits must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::cmp::Eq;
use lang::int::{u8, u64};
use lang::option::Option;

#[derive(Eq)]
struct Point {
    x: u64,
    y: u64,
}

#[derive(Eq)]
enum Shape {
    Empty,
    Rect(u64, u64),
}

struct Pair<T> {
    first: T,
    second: T,
}

enum Two<T> {
    Nothing,
    Both(T, T),
}

fn same<T: Eq>(a: &T, b: &T) -> bool {
    a == b
}

fn same_pair<T: Eq>(a: Pair<T>, b: Pair<T>) -> bool {
    a == b
}

fn same_two<T: Eq>(a: Two<T>, b: Two<T>) -> bool {
    a == b
}

fn check_same(k: u64) -> u8 {
    let j = k.wrapping_add(1u64);
    if same(&k, &j) { return 1u8; }
    if !same(&k, &k) { return 2u8; }
    let p = Point { x: 1u64, y: k };
    let q = Point { x: 1u64, y: j };
    if same(&p, &q) { return 3u8; }
    let r = Point { x: 1u64, y: k };
    if !same(&p, &r) { return 4u8; }
    let s = Shape::Rect(2u64, k);
    let t = Shape::Rect(2u64, j);
    if same(&s, &t) { return 5u8; }
    let e = Shape::Empty;
    if same(&s, &e) { return 6u8; }
    let o: Option<u64> = Option::Some(k);
    let m: Option<u64> = Option::Some(j);
    if same(&o, &m) { return 7u8; }
    0u8
}

fn check_generic(k: u64) -> u8 {
    let j = k.wrapping_add(1u64);
    if same_pair(Pair { first: 1u8, second: 2u8 }, Pair { first: 1u8, second: 3u8 }) { return 1u8; }
    if same_pair(Pair { first: (1u64, 2u64), second: (3u64, k) },
                 Pair { first: (1u64, 2u64), second: (3u64, j) }) { return 2u8; }
    if !same_pair(Pair { first: (1u64, k), second: (3u64, k) },
                  Pair { first: (1u64, k), second: (3u64, k) }) { return 3u8; }
    if same_two(Two::Both(k, k), Two::Both(k, j)) { return 4u8; }
    if same_two(Two::Both(k, k), Two::Nothing) { return 5u8; }
    let a: Two<u64> = Two::Nothing;
    let b: Two<u64> = Two::Nothing;
    if !same_two(a, b) { return 6u8; }
    0u8
}

pub fn main() -> u8 {
    let s = check_same(5u64);
    if s != 0u8 { return s; }
    let g = check_generic(5u64);
    if g != 0u8 { return 20u8.wrapping_add(g); }
    0u8
}
