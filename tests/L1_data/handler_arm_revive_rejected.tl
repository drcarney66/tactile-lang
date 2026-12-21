//! An arm may not run, so giving a consumed linear binding a new value there would leave it
//! holding nothing on the other path.
#![oracle(check_err("handler-arm-move"))]

use lang::int::{u8, u64};

linear struct H { fd: u64 }
fn close(h: H) { let H { fd } = h; }
fn mk() -> H { H { fd: 1u64 } }

effect Ping { fn ping(); }

fn run() with Ping { Ping::ping() }

fn f() with trap {
    let mut g = mk();
    close(g);
    handle run() with {
        Ping::ping() => {
            g = mk();
            resume
        }
    }
    close(g);
}

pub fn main() -> u8 { 0u8 }
