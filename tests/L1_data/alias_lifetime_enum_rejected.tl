//! The same through an enum payload, where the borrow is only reachable by matching.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u8;

pub enum E<'a> {
    N,
    S(&'a u8),
}

fn main() -> u8 {
    let mut x = 1u8;
    let e = E::S(&x);
    x = 5u8;
    match e {
        E::S(r) => {
            let v = *r;
            assert v == 1u8;
            v
        }
        E::N => 0u8,
    }
}
