//! A struct variant's field read through a union slot typed by another variant's struct takes its
//! own field type, not the other's.
#![oracle(unproved("proof failed for law `check_safe_assert_0`"))]
use lang::int::{u8, u64, usize};

pub struct Small { pub a: u8, pub b: u64, pub c: u64 }
pub struct Wide { pub x: u64 }
pub enum E { A(Small), B(Wide) }
pub struct H { pub e: E, pub k: u64 }

fn check(h: H) {
    match h.e {
        E::A(_) => {}
        E::B(w) => {
            let v = w.x;
            assert(v <= 255u64);
        }
    }
}

pub fn main() -> u8 {
    check(H { e: E::B(Wide { x: 1000u64 }), k: 0u64 });
    0u8
}
