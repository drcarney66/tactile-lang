//! An assignment arm does not write through a `&` parameter of the operation.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

effect Poke { fn poke(s: &S) -> u64; }

fn run(x: &S) with Poke { let _ = Poke::poke(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    handle { run(&a) } with { Poke::poke(s) => s.n = 5u64 };
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
