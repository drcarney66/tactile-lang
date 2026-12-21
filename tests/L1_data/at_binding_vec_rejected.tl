//! `a @ b` would give the vector two owners, each freeing it.
#![oracle(check_err("binding-alias"))]

use lang::int::{u8, u64};
use std::alloc::vec::Vec;
use std::alloc::alloc::Alloc;

pub fn main() -> u8 with Alloc + trap {
    let mut v: Vec<u64> = Vec::new();
    v.push(1u64);
    let n = match v {
        a @ b => {
            let mut x = a;
            let mut y = b;
            x.push(2u64);
            y.push(3u64);
            x.len() + y.len()
        }
    };
    u8::truncate(n as u64)
}
