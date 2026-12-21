//! Front-end negative oracle: an enum has only the variants it declares.
#![oracle(check_err("unknown-name"))]

use lang::int::u64;

enum Color {
    Red,
    Green,
}

pub fn main() -> (r: u64) {
    let c = Color::Blue;
    match c {
        Color::Red => 1u64,
        _ => 2u64,
    }
}
