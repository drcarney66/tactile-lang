//! Dropping `h` runs the destructor the dependency gives `Guard`, a field of it, which this file
//! never names: `quiet` acts on the world.
//! alone: check_err unknown-name
#![oracle(check_err("row-outgrows-boundary"))]

use lang::int::u64;

fn quiet() -> u64 with () {
    let h = dep::m::hold();
    0u64
}

pub fn f() -> u64 with () { quiet() }

fn main() -> u8 { 0u8 }
