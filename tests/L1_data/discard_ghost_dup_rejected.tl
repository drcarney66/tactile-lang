//! A generic ghost function duplicates its argument, which a linear token must not be.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

ghost fn dup<T>(ghost t: T) -> (r: (T, T)) { (t, t) }

pub fn twice() {
    let t = Tok { n: 1u32 };
    ghost {
        let (a, b) = dup(t);
        let x = eat(a);
        let y = eat(b);
    }
}

fn main() -> u8 { 0u8 }
