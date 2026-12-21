//! A handler arm runs once per `perform`, so it cannot take apart a linear value from outside it:
//! here `l` would be taken twice.
#![oracle(check_err("handler-arm-move"))]

use lang::int::{u8, u64};

effect Get { fn get() -> u64; }

linear struct L { v: u64 }
fn take(l: L) -> u64 { let L { v } = l; v }

fn run() -> u64 with Get { Get::get() + Get::get() }

fn f() -> u64 with trap {
    let l = L { v: 21u64 };
    handle run() with {
        Get::get() => { resume take(l) }
    }
}

pub fn main() -> u8 { 0u8 }
