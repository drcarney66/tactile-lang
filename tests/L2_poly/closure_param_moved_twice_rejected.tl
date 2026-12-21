//! A closure's parameter takes its type from the callee's `Fn` bound, so a method that takes it
//! by value moves it.
#![oracle(check_err("use-after-move"))]

use lang::int::{u8, u32};
use std::alloc::vec::Vec;

struct W {
    v: Vec<u32>,
}

impl W {
    fn take(self) -> u32 {
        0u32
    }
}

fn apply<R, F: FnOnce(W) -> R>(w: W, f: F) -> R {
    f(w)
}

pub fn twice(w: W) -> u32 {
    apply(w, |x| {
        let a = x.take();
        let _ = x.take();
        a
    })
}

pub fn main() -> u8 {
    0u8
}
