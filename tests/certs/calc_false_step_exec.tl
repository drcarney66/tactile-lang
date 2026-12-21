//! No step of a `calc` is checked: a function holding a false one is refused.
#![oracle(unproved("`calc` and `induction` blocks in executable code are not checked"))]

pub fn f(x: u64) -> u64 {
    calc {
        x;
        == 0u64 by crush;
    }
    x
}

pub fn main() -> u8 { 0u8 }
