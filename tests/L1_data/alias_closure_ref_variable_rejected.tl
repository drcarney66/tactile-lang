//! A closure points at the variable it captures, not at what the variable held: `r` cannot be
//! reassigned while `g` is live. The model kept the old `r`; the C back end read the new one.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }

pub fn main() -> u8 {
    let a = C { n: 5u64 };
    let b = C { n: 6u64 };
    let mut r = &a;
    let g = |y: u64| -> u64 { r.n };
    r = &b;
    u8::truncate(g(0u64))
}
