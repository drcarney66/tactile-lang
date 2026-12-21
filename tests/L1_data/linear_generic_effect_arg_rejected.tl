//! An effect's type parameter not relaxed with `?Discard` cannot be given a linear type: a
//! handler may drop the operation's argument.
#![oracle(check_err("linear-instantiation"))]

use lang::int::{u8, u64};

linear struct H { fd: u64 }

effect Sink<T> { fn put(h: T); }

fn run() with Sink<H> { Sink::put(H { fd: 3u64 }) }

fn f() with trap {
    handle run() with {
        Sink::put(h) => { resume }
    }
}

pub fn main() -> u8 { 0u8 }
