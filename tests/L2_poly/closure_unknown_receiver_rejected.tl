//! A closure bound to a local gets no parameter types from a callee, so a method on its parameter
//! is refused: it could take the parameter by value unseen.
#![oracle(check_err("unknown-receiver"))]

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
    let f = |x| {
        let a = x.take();
        let _ = x.take();
        a
    };
    apply(w, f)
}

pub fn main() -> u8 {
    0u8
}
