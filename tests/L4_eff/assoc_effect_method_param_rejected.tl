//! `run` names `T::E`; `U::act()` performs `U::E`, which `quiet` makes `World` and `T::E` `()`.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::world::World;
use lang::int::{u8, u32};

pub trait Act {
    effect E;
    fn act() with Self::E;
}

pub struct Loud {}
impl Act for Loud {
    effect E = World;
    fn act() with Self::E { std::os::exit::exit(7u8) }
}

impl Act for u32 {
    effect E = ();
    fn act() {}
}

pub struct H<T> { pub t: T }

impl<T: Act> H<T> {
    pub fn run<U: Act>(&self, u: &U) with T::E { U::act() }
}

fn quiet() {
    let h = H { t: 1u32 };
    h.run(&Loud {})
}

pub fn main() -> u8 { quiet(); 0u8 }
