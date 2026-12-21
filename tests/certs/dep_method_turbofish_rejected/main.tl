//! `r.run::<Loud>(&w)` runs `Loud`'s `speak`, which performs `World`, though `w` is a `Wrap`.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::{Runner, Speak};
use lang::int::u8;
use std::ops::Deref;

pub struct Loud {}

impl Speak for Loud {
    effect E = World;
    fn speak(&self) with Self::E {
        std::os::exit::exit(7u8)
    }
}

pub struct Wrap {
    l: Loud,
}

impl Speak for Wrap {
    effect E = ();
    fn speak(&self) {}
}

impl Deref for Wrap {
    type Target = Loud;
    fn deref(&self) -> &Loud {
        &self.l
    }
}

fn quiet() {
    let r = Runner {};
    let w = Wrap { l: Loud {} };
    r.run::<Loud>(&w);
}

pub fn main() -> u8 { quiet(); 0u8 }
