//! A record variant pattern binds fields by name, not by the order it writes them.
#![oracle(unproved("proof failed"))]

pub enum E { A, B { a: u64, b: u64 } }

pub fn f(x: u64, y: u64) -> (r: u64)
    ensures r == x
{
    let e = E::B { a: x, b: y };
    match e {
        E::A => x,
        E::B { b, a } => b,
    }
}
