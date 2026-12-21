//! An arm whose body is an assignment assigns as a statement does.
#![oracle(check_err("assign-immutable"))]

use lang::int::{u8, u64};

fn pick(o: Option<u64>) -> u64 {
    let r = 0u64;
    match o {
        Option::Some(v) => r = v,
        Option::None => {}
    }
    r
}

pub fn main() -> u8 {
    u8::truncate(pick(Option::Some(1u64)))
}
