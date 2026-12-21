//! A linear type may instantiate a type parameter relaxed with `?Discard`, whether the generic
//! function borrows it or takes it by value.
#![oracle(pass)]

use lang::int::{u8, u64};

linear struct H { fd: u64 }

fn peek<T: ?Discard>(x: &T) {}

fn pass<T: ?Discard>(x: T) -> T { x }

fn f(h: H) {
    peek(&h);
    let H { fd: _ } = pass(h);
}

pub fn main() -> u8 { 0u8 }
