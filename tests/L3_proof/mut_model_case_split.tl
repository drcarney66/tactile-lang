//! A caller of a model with an early return splits on its conditions after the callee's state
//! was folded into them. The prover used to unfold `_inst_dec_not` there into lambda binders that
//! normalization never reaches, and abstracting the other copy of the condition gave an ill-typed
//! motive that the kernel refused (`appTypeMismatch`). `pure` is the same split without `&mut`.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8};

#[derive(Copy, Clone)]
pub struct P { pub x: u8, pub y: u8 }

pub open(pub) fn six(p: &mut P)
    ensures p.x >= 6u8
{
    p.x = 6u8;
    if p.y != p.x {
        return;
    }
}

pub open(pub) fn twice(a: u8, b: u8) -> (r: u8)
    ensures r <= 6u8
{
    let mut s: P = P { x: a, y: b };
    six(&mut s);
    six(&mut s);
    s.x
}

pub open(pub) fn pure_six(p: P) -> (r: P)
    ensures r.x >= 6u8
{
    let q = P { x: 6u8, y: p.y };
    if q.y != q.x {
        q
    } else {
        q
    }
}

pub open(pub) fn pure(a: u8, b: u8) -> (r: u8)
    ensures r <= 6u8
{
    let s: P = P { x: a, y: b };
    let s1 = pure_six(s);
    let s2 = pure_six(s1);
    s2.x
}

pub fn main() -> u8 {
    if twice(0u8, 6u8) != 6u8 || twice(9u8, 1u8) != 6u8 { return 1u8; }
    if pure(0u8, 6u8) != 6u8 || pure(9u8, 1u8) != 6u8 { return 2u8; }
    0u8
}
