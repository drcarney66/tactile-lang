//! `S::call::<Loud, Quiet>` runs `Loud::run`, so `go` needs `World`: a turbofish on a type's
//! method names the `impl`s whose `E` the call may perform.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::world::World;
use lang::int::u8;

pub trait Tr { effect E; fn run() with Self::E; }

pub struct Loud {}
impl Tr for Loud {
    effect E = World;
    fn run() with Self::E { std::os::exit::exit(3u8) }
}

pub struct Quiet {}
impl Tr for Quiet {
    effect E = ();
    fn run() with Self::E {}
}

pub struct S {}
impl S {
    pub fn call<T: Tr, U: Tr>(u: U) with T::E { T::run() }
}

pub fn go() { S::call::<Loud, Quiet>(Quiet {}) }
pub fn main() -> u8 { go(); 0u8 }
