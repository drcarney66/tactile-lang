//! H13a positive oracle: literal, or-, guarded and nested patterns are proved and executed with
//! their source meaning.
#![oracle(pass)]
#![run(138)]

use lang::int::u64;

struct Pt { x: u64, y: u64 }

fn lit(n: u64) -> (r: u64)
    ensures r >= 1u64 && r <= 4u64
{
    match n {
        0u64 => 1u64,
        1u64 | 2u64 => 2u64,
        k if k > 100u64 => 3u64,
        _ => 4u64,
    }
}

fn exact(n: u64) -> (r: u64)
    requires n == 2u64
    ensures r == 2u64
{
    match n {
        0u64 => 1u64,
        1u64 | 2u64 => 2u64,
        _ => 4u64,
    }
}

fn nested(x: u64) -> (r: u64)
    ensures r <= 9u64
{
    match (Pt { y: x, x: 3u64 }) {
        Pt { x: 3u64, y: 0u64 } => 0u64,
        Pt { x: _, y: 1u64 } => 5u64,
        _ => 9u64,
    }
}

pub fn main() -> (r: u64) {
    let a = lit(0u64);
    let b = lit(2u64);
    let c = lit(200u64);
    let d = lit(7u64);
    let e = exact(2u64);
    let f = nested(0u64);
    let g = nested(1u64);
    let h = nested(7u64);
    let s = a.wrapping_mul(10000000u64)
        .wrapping_add(b.wrapping_mul(1000000u64))
        .wrapping_add(c.wrapping_mul(100000u64))
        .wrapping_add(d.wrapping_mul(10000u64))
        .wrapping_add(e.wrapping_mul(1000u64))
        .wrapping_add(f.wrapping_mul(100u64))
        .wrapping_add(g.wrapping_mul(10u64))
        .wrapping_add(h);
    s % 251u64
}
