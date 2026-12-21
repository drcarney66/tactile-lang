//! `impl Tr for Q` is `S`'s, not `a::S`'s: `g(S {})` does its `World`, which `go` does not declare.
#![oracle(rejected)]

use lang::world::World;
use std::alloc::alloc::Alloc;

pub trait Tr { effect E; fn run(&self) with Self::E; }

pub struct S {}
type Q = S;
impl Tr for Q {
    effect E = World;
    fn run(&self) with Self::E { std::os::exit::exit(3u8) }
}

mod a {
    pub struct S {}
    impl crate::Tr for S {
        effect E = Alloc;
        fn run(&self) with Self::E {}
    }
}

fn g<T: Tr>(t: T) with T::E { t.run() }
pub fn go() with Alloc { g(S {}) }
pub fn main() -> u8 with Alloc { go(); 0u8 }
