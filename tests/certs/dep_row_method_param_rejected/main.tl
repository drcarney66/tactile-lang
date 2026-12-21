//! `Holder::go` names the method's parameter `X::E` but runs `Y`'s `speak`.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::{Holder, Speak};
use lang::int::u8;
use lang::world::World;

pub struct Loud {}

impl Speak for Loud {
    effect E = World;
    fn speak(&self) with Self::E {
        std::os::exit::exit(7u8)
    }
}

pub struct Mute {}

impl Speak for Mute {
    fn speak(&self) {}
}

fn quiet() {
    let h = Holder { y: Loud {} };
    let m = Mute {};
    h.go(&m);
}

pub fn main() -> u8 { quiet(); 0u8 }
