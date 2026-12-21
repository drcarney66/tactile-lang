//! Front-end negative oracle: a pattern must name a variant, struct or constant of the type it
//! matches.
#![oracle(check_err("unknown-variant"))]

use lang::int::u64;

enum Color {
    Red,
    Green,
}

fn code(c: Color) -> (r: u64) {
    match c {
        Color::Blue => 1u64,
        _ => 2u64,
    }
}
