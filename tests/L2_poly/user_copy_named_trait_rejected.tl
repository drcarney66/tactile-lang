//! A trait of this file named `Copy` is not `lang`'s: a `T` it bounds is moved.
#![oracle(check_err("use-after-move"))]

pub trait Copy { fn nop(&self); }

fn twice<T: Copy>(x: T) -> (T, T) { (x, x) }

pub fn main() -> u8 { 0u8 }
