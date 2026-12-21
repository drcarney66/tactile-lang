//! Front-end negative oracle: a default trait method has no impl item to call, so the program is
//! not accepted (it used to link against an undefined symbol).
#![oracle(unproved("calls to trait default methods are not supported"))]

use lang::int::u64;

struct Cell { v: u64 }

trait Get {
    fn get(&self) -> u64;
    fn twice(&self) -> u64 { self.get().wrapping_mul(2u64) }
}

impl Get for Cell {
    fn get(&self) -> u64 { self.v }
}

pub fn main() -> (r: u64) {
    let c = Cell { v: 21u64 };
    c.twice()
}
