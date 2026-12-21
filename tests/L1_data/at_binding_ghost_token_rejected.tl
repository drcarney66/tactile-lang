//! `x @ y` would duplicate a linear ghost token.
#![oracle(check_err("binding-alias"))]

use lang::int::u8;

linear ghost struct Tok { n: Nat }

fn f(ghost t: Tok) {
    ghost {
        match t {
            x @ y => {
                let Tok { n } = x;
                let Tok { n: m } = y;
            }
        }
    }
}

pub fn main() -> u8 { 0u8 }
