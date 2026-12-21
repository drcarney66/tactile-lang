//! A closure result of a type parameter may borrow its argument, so it does not escape the argument.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn get<K, F: Fn(&S) -> K>(f: F) -> K {
    let s = S { n: 1u64 };
    let k = f(&s);
    k
}

pub fn main() -> u8 {
    let r: &S = get(|p: &S| p);
    if r.n == 1u64 { 0u8 } else { 1u8 }
}
