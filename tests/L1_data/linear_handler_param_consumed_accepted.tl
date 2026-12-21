//! A handler arm that consumes its linear argument passes the front end.
#![oracle(unproved("effect handlers (`handle`) are not supported"))]

use lang::int::{u8, u64};

linear struct H { fd: u64 }
fn close(h: H) { let H { fd } = h; }

effect Sink { fn put(h: H) -> u64; }

fn run() -> u64 with Sink { Sink::put(H { fd: 3u64 }) }

fn f() -> u64 with trap {
    handle run() with {
        Sink::put(h) => {
            close(h);
            resume 1u64
        }
    }
}

pub fn main() -> u8 { 0u8 }
