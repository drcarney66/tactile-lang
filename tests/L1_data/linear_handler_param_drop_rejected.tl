//! A handler arm binds an operation's arguments as the operation declares them, so it must consume
//! a linear one. The bindings had no type and so were never checked.
#![oracle(check_err("linear-leak"))]

use lang::int::{u8, u64};

linear struct H { fd: u64 }

effect Sink { fn put(h: H) -> u64; }

fn run() -> u64 with Sink { Sink::put(H { fd: 3u64 }) }

fn f() -> u64 with trap {
    handle run() with {
        Sink::put(h) => { resume 1u64 }
    }
}

pub fn main() -> u8 { 0u8 }
