//! `f` calls `Speak::speak`, but the back ends would run the inherent `speak` of `S`, which
//! performs `World`.
#![oracle(check_err("impl-shadowed"))]

use lang::int::u8;
use lang::world::World;

pub trait Speak {
    fn speak(&self);
}

pub struct S {}

impl Speak for S {
    fn speak(&self) {}
}

impl S {
    fn speak(&self) with World {
        std::os::exit::exit(7u8)
    }
}

fn f<T: Speak>(t: &T) {
    t.speak();
}

pub fn main() -> u8 {
    let s = S {};
    f(&s);
    0u8
}
