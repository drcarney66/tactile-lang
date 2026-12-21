//! An impl that proves its lang-trait law for its own `eq` passes.
#![oracle(pass)]

use lang::cmp::Eq;
use lang::int::u8;

pub enum Mode {
    Fresh,
    Resident,
    Dev,
}

impl Eq for Mode {
    open fn eq(&self, other: &Mode) -> bool
    {
        match (self, other) {
            (Mode::Fresh, Mode::Fresh) | (Mode::Resident, Mode::Resident) | (Mode::Dev, Mode::Dev) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) { match a { Mode::Fresh => match b { Mode::Fresh => by crush([Mode::eq]), _ => by crush([Mode::eq]) }, Mode::Resident => match b { Mode::Resident => by crush([Mode::eq]), _ => by crush([Mode::eq]) }, Mode::Dev => match b { Mode::Dev => by crush([Mode::eq]), _ => by crush([Mode::eq]) } } }
}

pub fn main() -> u8 {
    let a = Mode::Fresh;
    let b = Mode::Dev;
    if a.eq(&b) { 1u8 } else { 0u8 }
}
