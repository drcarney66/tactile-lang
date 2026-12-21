//! Writes to ghost fields are part of the functional model: facts about the written values are
//! proved, by the function and by its callers. `main` checks the executable fields on the machine.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64};
use lang::seq::Seq;

pub struct G {
    pub a: u64,
    ghost g: u64,
    ghost h: u64,
}

pub struct Log {
    pub n: u64,
    ghost items: Seq<u64>,
}

pub open(pub) fn bump(s: &mut G)
    ensures s.a == 5u64 && s.g == 9u64 && s.h == 8u64
{
    s.a = 5u64;
    ghost { s.g = 8u64; s.h = s.g; s.g = 9u64; }
}

pub open(pub) fn bump_value(t: G) -> (r: G)
    ensures r.g == t.a && r.h == t.h
{
    let mut s = t;
    ghost s.g = s.a;
    s
}

pub open(pub) fn bump_some(s: &mut G)
    ensures old(s).a == 0u64 ==> s.g == 9u64
{
    if s.a == 0u64 {
        ghost s.g = 9u64;
    }
}

pub open(pub) fn push(l: &mut Log, x: u64)
    requires l.n < 100u64
    ensures l.n == old(l).n + 1u64 && l.items == old(l).items.push(x)
{
    l.n += 1u64;
    ghost l.items = l.items.push(x);
}

pub open(pub) fn caller() -> (r: u64)
    ensures r == 5u64
{
    let mut s = G { a: 3u64, ghost g: 0u64, ghost h: 0u64 };
    bump(&mut s);
    assert(s.g == 9u64 && s.h == 8u64);
    s.a
}

pub fn main() -> u8 {
    let mut l = Log { n: 0u64, ghost items: Seq::empty() };
    push(&mut l, 4u64);
    let mut s = G { a: 0u64, ghost g: 0u64, ghost h: 0u64 };
    bump_some(&mut s);
    let t = bump_value(s);
    if caller() == 5u64 && l.n == 1u64 && t.a == 0u64 { 0u8 } else { 1u8 }
}
