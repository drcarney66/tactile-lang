//! `==` and `<` call a hand-written `impl Eq` or `impl Ord`: against a unit variant, on a
//! fieldless enum, and past an inherent method of the same name. The impls here are deliberately
//! not structural, so a comparison of representations shows. The back end may refuse a unit, but
//! what it emits must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::ordering::Ordering;

enum Any {
    Num(u64),
    Unit,
}

impl Eq for Any {
    fn eq(&self, other: &Any) -> bool { true }
}

enum Coin {
    Heads,
    Tails,
}

impl Eq for Coin {
    fn eq(&self, other: &Coin) -> bool { true }
}

struct Parity {
    v: u64,
}

impl Parity {
    fn eq(&self, other: &Parity) -> bool { false }
}

impl Eq for Parity {
    fn eq(&self, other: &Parity) -> bool { self.v % 2u64 == other.v % 2u64 }
}

/// Inside `cmp`, `<` on `Level` itself is declaration order.
enum Level {
    Low,
    High,
}

impl Eq for Level {
    fn eq(&self, other: &Level) -> bool { *self == *other }
}

impl Ord for Level {
    fn cmp(&self, other: &Level) -> Ordering {
        if *self < *other {
            Ordering::Less
        } else if *self > *other {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

fn same<T: Eq>(a: &T, b: &T) -> bool {
    a == b
}

fn check_variants(k: u64) -> u8 {
    let x = Any::Num(k);
    if x != Any::Unit { return 1u8; }
    if !(x == Any::Unit) { return 2u8; }
    let y = Any::Num(k);
    if Any::Unit != y { return 3u8; }
    let h = Coin::Heads;
    let t = Coin::Tails;
    if h != t { return 4u8; }
    let p1 = (Coin::Heads, k);
    let p2 = (Coin::Tails, k);
    if p1 != p2 { return 5u8; }
    if !same(&h, &t) { return 6u8; }
    0u8
}

fn check_inherent(k: u64) -> u8 {
    let p = Parity { v: k };
    let q = Parity { v: k.wrapping_add(2u64) };
    if p != q { return 1u8; }
    if !same(&p, &q) { return 2u8; }
    let a = (Parity { v: k }, 1u8);
    let b = (Parity { v: k.wrapping_add(4u64) }, 1u8);
    if a != b { return 3u8; }
    0u8
}

fn check_order() -> u8 {
    let low = Level::Low;
    let high = Level::High;
    if !(low < high) { return 1u8; }
    if low >= high { return 2u8; }
    if low == high { return 3u8; }
    0u8
}

pub fn main() -> u8 {
    let v = check_variants(7u64);
    if v != 0u8 { return v; }
    let i = check_inherent(7u64);
    if i != 0u8 { return 20u8.wrapping_add(i); }
    let o = check_order();
    if o != 0u8 { return 40u8.wrapping_add(o); }
    0u8
}
