//! `s.call::<Loud>()` runs `Loud::run`, so `go` needs `World`.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::world::World;
use lang::int::u8;

pub trait Tr { effect E; fn run() with Self::E; }

pub struct Loud {}
impl Tr for Loud {
    effect E = World;
    fn run() with Self::E { std::os::exit::exit(3u8) }
}

pub struct S {}
impl S {
    pub fn call<T: Tr>(&self) with T::E { T::run() }
}

pub fn go() { let s = S {}; s.call::<Loud>() }
pub fn main() -> u8 { go(); 0u8 }
