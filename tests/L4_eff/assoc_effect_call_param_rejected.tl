//! `inner(u)` performs `U::E`, which the row `T::E` of `outer` does not name.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::world::World;
use lang::int::u8;

pub trait Act {
    effect E;
    fn act() with Self::E;
    fn me(&self) with Self::E;
}

pub struct Loud {}
impl Act for Loud {
    effect E = World;
    fn act() with Self::E { std::os::exit::exit(7u8) }
    fn me(&self) with Self::E { std::os::exit::exit(7u8) }
}

pub struct Quiet {}
impl Act for Quiet {
    effect E = ();
    fn act() {}
    fn me(&self) {}
}

fn inner<V: Act>(v: &V) with V::E { v.me() }

fn outer<T: Act, U: Act>(t: &T, u: &U) with T::E { inner(u) }

fn quiet() { outer(&Quiet {}, &Quiet {}) }

pub fn main() -> u8 { quiet(); 0u8 }
