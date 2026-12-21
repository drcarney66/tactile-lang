//! A handler arm may not resume with a reference to its own local.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

pub effect Get {
    fn get() -> &[u64];
}

fn run() -> u64 with Get {
    let r = Get::get();
    r[0usize]
}

fn f() -> u64 {
    handle run() with {
        Get::get() => {
            let t = [1u64];
            resume(&t)
        }
    }
}

pub fn main() -> u8 { 0u8 }
