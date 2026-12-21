//! `impl Trait for &[T]` takes `&mut &[T]`, so a `mut` slice variable is borrowed, not its elements.
//! (Neither back end compiles such a method yet; both refuse it.)
#![oracle(pass)]

use lang::int::{u64, usize};

pub trait Advance {
    fn advance(&mut self);
}

impl<'a> Advance for &'a [u64] {
    fn advance(&mut self) {
        if self.len() > 0usize {
            *self = &self[1usize..];
        }
    }
}

pub fn skip_one(a: &[u64; 3]) {
    let mut s: &[u64] = a;
    s.advance();
}
