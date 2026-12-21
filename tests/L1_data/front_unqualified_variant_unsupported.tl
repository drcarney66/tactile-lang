//! Front-end negative oracle: an unqualified constructor was compiled as a call of an undefined
//! function.
#![oracle(unproved("unqualified constructors are not supported"))]

use lang::int::u32;

enum E { Wrap(u32), Empty }

pub fn main() -> (r: u32) {
    let x = Wrap(3u32);
    match x { E::Wrap(v) => v, E::Empty => 0u32 }
}
