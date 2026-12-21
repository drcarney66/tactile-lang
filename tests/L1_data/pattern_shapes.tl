//! Patterns of the value's own shape, through references and unknown types.
#![oracle(pass)]

use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::bool::bool;

struct P { a: u8, b: bool }
struct W(u64);

enum E { V { x: u64 }, T(u8, bool), U }

impl P {
    fn sum(&self) -> u8 {
        let Self { a, b } = self;
        if *b { *a } else { 0u8 }
    }
}

fn refs(x: &&(u8, bool)) -> u8 {
    let (a, b) = x;
    if *b { *a } else { 1u8 }
}

fn lits(n: u8, c: bool, o: Option<u64>) -> u8 {
    match (n, c) {
        (0u8, true) => 1u8,
        (1u8..=9u8, false) => 2u8,
        _ => match &o {
            Option::Some(0u64) => 3u8,
            Option::Some(_) | Option::None => 4u8,
        },
    }
}

fn ctors(e: &E, w: W, u: ()) -> u64 {
    let W(n) = w;
    let () = u;
    match e {
        E::V { x } => *x,
        E::T(_, true) => n,
        E::T(k, false) => 0u64,
        E::U => 1u64,
    }
}

pub fn main() -> u8 {
    0u8
}
