//! The trait lets `go` perform its own `U::E`; an `impl` row naming `T::E` is another effect.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::world::World;
use lang::int::u8;

pub trait Act {
    effect E;
    fn act() with Self::E;
}

pub struct Loud {}
impl Act for Loud {
    effect E = World;
    fn act() with Self::E { std::os::exit::exit(7u8) }
}

pub struct Quiet {}
impl Act for Quiet {
    effect E = ();
    fn act() {}
}

pub trait Runner { fn go<U: Act>(&self, u: &U) with U::E; }

pub struct H<T> { pub t: T }

impl<T: Act> Act for H<T> {
    effect E = ();
    fn act() {}
}

impl<T: Act> Runner for H<T> {
    fn go<U: Act>(&self, u: &U) with T::E { T::act() }
}

fn f<R: Runner + Act>(r: &R) with R::E { r.go(&Quiet {}) }

fn quiet() {
    let h = H { t: Loud {} };
    f(&h)
}

pub fn main() -> u8 { quiet(); 0u8 }
