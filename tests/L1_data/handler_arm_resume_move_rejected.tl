//! A resuming handler arm runs once per `perform`, so it cannot move any value from outside it.
#![oracle(check_err("handler-arm-move"))]

use lang::int::{u8, u64};

effect Ping { fn ping(); }

struct B { v: u64 }
fn drop_b(b: B) {}

fn run() with Ping { Ping::ping(); Ping::ping(); }

fn f(b: B) {
    handle run() with {
        Ping::ping() => {
            drop_b(b);
            resume
        }
    }
}

pub fn main() -> u8 { 0u8 }
