//! A closure passed to a method takes its parameter's type from the method's `Fn` bound, so a
//! method that takes it by value moves it.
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

struct Holder<T> {
    w: T,
}

impl<T> Holder<T> {
    fn with<R, F: FnOnce(T) -> R>(self, f: F) -> R {
        f(self.w)
    }
}

pub fn twice(h: Holder<W>) -> u32 {
    h.with(|x| {
        let a = x.take();
        let _ = x.take();
        a
    })
}

pub fn main() -> u8 {
    0u8
}
