//! A write through a binding of `&mut` pattern matching lands in the matched value, which may not
//! keep a borrow of an iteration's local.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};
use lang::option::Option;

fn f(n: u64) -> u64 {
    let z = 0u64;
    let mut o: Option<&u64> = Option::Some(&z);
    for i in 0u64..n {
        let a = i;
        match &mut o {
            Option::Some(r) => { *r = &a; }
            Option::None => {}
        }
    }
    match o { Option::Some(r) => *r, Option::None => 0u64 }
}

pub fn main() -> u8 { 0u8 }
