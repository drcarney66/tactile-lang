//! `Pair::go` names `X::E` but runs `Y`'s `speak`.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::{Pair, Speak};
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
    effect E = ();
    fn speak(&self) {}
}

fn quiet() {
    let p = Pair { x: Mute {}, y: Loud {} };
    p.go();
}

pub fn main() -> u8 { quiet(); 0u8 }
