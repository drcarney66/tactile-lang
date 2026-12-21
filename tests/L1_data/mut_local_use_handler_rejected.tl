//! A local `use` does not let a handler arm write through `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use Color::Red;

pub enum Color { Red, Green }

pub struct S { pub n: u64 }

effect Poke { fn poke(s: &S); }

fn run(x: &S) with Poke { Poke::poke(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    handle { run(&a) } with { Poke::poke(s) => { s.n = 5u64; resume } };
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
