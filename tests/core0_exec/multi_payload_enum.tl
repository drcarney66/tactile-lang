//! execution regression: multi-payload enum variants (`[tag, f0, f1, f2]`), `>16B` `x8`
//! indirect return, `&Enum` reference matching, and record variants with mixed payload widths
//! (expected: `165`).

use lang::int::{u8, u64};

pub struct Pair2 {
    pub x: u64,
    pub y: u64,
}

pub enum Cmd {
    Pair(u64, u64),
    Triple(u64, u64, u64),
    Empty,
}

pub enum MixedRec {
    Rec { b: u64, a: u64 },
    WithPair(Pair2, u64),
    NoneTag,
}

fn make_triple(base: u64) -> Cmd {
    Cmd::Triple(base, 20u64, 3u64)
}

fn eval_ref(c: &Cmd) -> u64 {
    match c {
        Cmd::Pair(a, b) => *a + *b,
        Cmd::Triple(a, b, d) => *a + *b + *d,
        Cmd::Empty => 7u64,
    }
}

fn eval_mixed(m: MixedRec) -> u64 {
    match m {
        MixedRec::Rec { a, b } => a * 10u64 + b,
        MixedRec::WithPair(p, z) => p.x + p.y + z,
        MixedRec::NoneTag => 5u64,
    }
}

pub fn main() -> u8 {
    let p = Cmd::Pair(10u64, 25u64);
    let t = make_triple(100u64);
    let e = Cmd::Empty;
    let base = eval_ref(&p) + eval_ref(&t) + eval_ref(&e); // 35 + 123 + 7 = 165
    let m1 = eval_mixed(MixedRec::Rec { a: 4u64, b: 2u64 }); // 42
    let m2 = eval_mixed(MixedRec::WithPair(Pair2 { x: 10u64, y: 20u64 }, 30u64)); // 60
    let m3 = eval_mixed(MixedRec::NoneTag); // 5
    let adj: u64 = if m1 + m2 + m3 == 107u64 { 0u64 } else { 50u64 };
    u8::truncate(base + adj)
}
