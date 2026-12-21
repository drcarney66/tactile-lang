//! A write through a `&mut` reference bound by a pattern, a `mut` binding in a pattern and a
//! trait's `&mut self` method on a generic parameter are allowed. The prover refuses the first
//! (a write through a `&mut` binding into another value) as unsupported.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};
use lang::option::Option;

pub struct S { pub n: u64 }

pub trait Bump {
    fn bump(&mut self);
}

impl Bump for S {
    fn bump(&mut self) {
        self.n = self.n.wrapping_add(1u64);
    }
}

fn matched(o: &mut Option<u64>) {
    match o {
        Option::Some(v) => *v = 8u64,
        Option::None => {}
    }
}

fn bump_generic<T: Bump>(x: &mut T) {
    x.bump();
}

pub fn main() -> u8 {
    let mut o = Option::Some(0u64);
    matched(&mut o);
    let n = match o {
        Option::Some(mut v) => {
            v = v.wrapping_add(1u64);
            v
        }
        Option::None => 0u64,
    };
    let mut s = S { n: 0u64 };
    bump_generic(&mut s);
    s.bump();
    if n == 9u64 && s.n == 2u64 { 0u8 } else { 1u8 }
}
